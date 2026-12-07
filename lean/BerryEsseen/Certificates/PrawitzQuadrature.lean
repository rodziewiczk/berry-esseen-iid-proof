module

public meta import Lean
public import BerryEsseen.Certificates.PrawitzCellData
public import BerryEsseen.Certificates.FourierIntervalBounds
public import BerryEsseen.Analysis.PrawitzCellMajorants

/-!
# Verified Prawitz Quadrature and Cover Checkers (`formalize/finite-fourier-n20`)

This module connects the computable `2^60` fixed-point `SInt` / `DInterval` / `Jet2`
evaluator (`FourierIntervalBounds`) and the support-free cell/strip probability
majorants (`PrawitzCellMajorants`) to complete finite Prawitz certificate verification
(`PrawitzCellData`) by kernel definitional reduction (`:= rfl`):

1. **Pure kernel-reducible executable checkers (Section 1):**
   - Built solely from `Bool`, `Nat`, `URat`, `SInt`, `DInterval`, and `Jet2`
     primitives (`0` `Int`, `Rat`, `ℚ`, `ℝ`, `Float`, `Nat.gcd`, or `WellFounded`
     dependencies), using `.letForce` WHNF normalization and balanced binary-tree
     segment reduction (`reduceContiguousSegments`) so large panel partitions reduce
     cleanly within default `maxRecDepth = 512`.
   - Strict `.valid` gating on every `URat` across cover, strip, cell, panel, and
     `SqChoiceMode.const` payloads (`SqChoiceMode.valid`, `ModulusMode.valid`,
     `PrawitzLowPanelSpec.valid`, `PrawitzHighPanelSpec.valid`).
   - Exact midpoint/width construction (`midpointAndWidth`), cell `jsquare`
     interval builder (`cellJsquareDI`), whole-panel midpoint + curvature / Darboux
     combinator (`quadPanelUpper`), modulus 2-jet evaluator (`evalModulusJetChecked`),
     smooth and Darboux low/high panel evaluators (`evalLowPanelChecked`,
     `evalHighPanelChecked`), and contiguous panel-tree checkers (`checkLowPanels`,
     `checkHighPanels`).
   - Cell, strip, and cover boolean verifiers (`checkHCellSpec`,
     `checkRhoStripHeader`, `checkRhoStripSpec`, `checkCoverHeader`,
     `checkCoverSpec`) using exact `Nat` cross-multiplication for `zetaLo`,
     `surrogateB` lower-rounding, and squared score comparison
     `n * totalHi^2 < (target * rhoLo)^2`.

2. **Unconditional real soundness theorems (Section 2):**
   - Modular per-cell and per-strip assembly theorems (`checkRhoStripSpec_of_cells`,
     `checkCoverSpec_of_strips`) enabling parallel per-cell `:= rfl` elaboration.
   - End-to-end unconditional score bounds on actual `StandardizedLaw P` with zero
     bounded-support, higher-moment, or no-zero-atom hypotheses:
     * `StandardizedLaw.normalizedScore_lt_of_checkHCellSpec`
     * `StandardizedLaw.normalizedScore_lt_of_checkRhoStripSpec`
     * `StandardizedLaw.normalizedScore_lt_of_checkCoverSpec`
-/

@[expose] public section

/-- Assigns `@Eq.refl Bool true` directly to a `... = true` goal so Lean's C++ kernel
verifies definitional equality directly without interpreted `Meta.isDefEq` recursion-depth
limits (producing the literal proof term `Eq.refl true` with zero computational axioms). -/
elab "prawitz_kernel_rfl" : tactic => do
  let prf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign prf
  Lean.Elab.Tactic.replaceMainGoal []

/-- Assigns `@Eq.refl ty rhs` directly to a concrete `lhs = rhs` equality goal so Lean's
C++ kernel verifies definitional equality directly without interpreted `Meta.isDefEq`
recursion-depth limits (producing the literal proof term `Eq.refl rhs` with zero axioms). -/
elab "prawitz_kernel_eq_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tgt ← Lean.instantiateMVars (← g.getType)
  let some (ty, _, rhs) := tgt.eq?
    | Lean.Meta.throwTacticEx `prawitz_kernel_eq_rfl g m!"expected equality goal, got {tgt}"
  let u ← Lean.Meta.getLevel ty
  let prf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) ty rhs
  g.assign prf
  Lean.Elab.Tactic.replaceMainGoal []

namespace BerryEsseen

/-! ## 1. Pure Kernel-Reducible Quadrature, Cell, Strip, and Cover Checkers -/

/-- Strict denominator validity check on `SqChoiceMode` (`cap.valid` for `.const cap`). -/
def SqChoiceMode.valid : SqChoiceMode → Bool
  | .left => true
  | .right => true
  | .const cap => cap.valid

/-- Strict denominator validity check on `ModulusMode` (`reSq.valid` for `.coord reSq`). -/
def ModulusMode.valid : ModulusMode → Bool
  | .one => true
  | .line => true
  | .curve => true
  | .coord reSq => reSq.valid

/-- Strict denominator validity check on all `URat` payloads of `PrawitzLowPanelSpec`. -/
def PrawitzLowPanelSpec.valid (p : PrawitzLowPanelSpec) : Bool :=
  p.tL.valid && p.tR.valid &&
    match p.smooth with
    | none => true
    | some (modMode, _, errSq) => modMode.valid && errSq.valid

/-- Strict denominator validity check on all `URat` payloads of `PrawitzHighPanelSpec`. -/
def PrawitzHighPanelSpec.valid (p : PrawitzHighPanelSpec) : Bool :=
  p.tL.valid && p.tR.valid &&
    match p.smooth with
    | none => true
    | some (modMode, _) => modMode.valid

/-- Structural 1-step boolean universal check on a list. -/
def allBoolList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: rest => p x && allBoolList p rest

/-- Structural 1-step boolean existential check on a list. -/
def anyBoolList {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: rest => p x || anyBoolList p rest

/-- Maximum element of a `List Nat` (`0` on `[]`). -/
def maxNatList : List Nat → Nat
  | [] => 0
  | n :: rest => Nat.max n (maxNatList rest)

/-- Contiguous interval segment `[lo, hi]` carrying an accumulated payload `val`. -/
structure PanelSeg (β : Type) where
  lo : URat
  hi : URat
  val : β

/-- Combines two adjacent `PanelSeg` nodes when `URat.eqVal s1.hi s2.lo` holds. -/
def combPanelSeg {β : Type} (comb : β → β → Option β)
    (s1 s2 : PanelSeg β) : Option (PanelSeg β) :=
  if URat.eqVal s1.hi s2.lo then
    match comb s1.val s2.val with
    | none => none
    | some v => some ⟨s1.lo, s2.hi, v⟩
  else none

/-- Structural 1-step `List.rec` pairwise reduction pass (halving list length per pass
without `List.brecOn` or `WellFounded`). -/
def pairReduceAux {α : Type} (comb : α → α → Option α) :
    Option (Option α) → List (Option α) → List (Option α)
  | none, [] => []
  | some ox, [] => [ox]
  | none, ox :: rest => pairReduceAux comb (some ox) rest
  | some ox, oy :: rest =>
      let r := match ox, oy with
        | some vx, some vy => comb vx vy
        | _, _ => none
      r :: pairReduceAux comb none rest

/-- Balanced binary-tree reduction over `List (Option α)` with explicit fuel (`20`
suffices for up to `2^20 = 1,048,576` panels at logarithmic stack depth). -/
def treeReduceAux {α : Type} (comb : α → α → Option α) :
    Nat → List (Option α) → Option α
  | 0, _ => none
  | Nat.succ fuel, xs =>
      match xs with
      | [] => none
      | ox :: rest =>
          match rest with
          | [] => ox
          | _ => treeReduceAux comb fuel (pairReduceAux comb none xs)

/-- Structural 1-step `Option`-leaf mapper. -/
def mapLeafOption {α β : Type} (f : α → Option β) : List α → List (Option β)
  | [] => []
  | x :: rest => f x :: mapLeafOption f rest

/-- Evaluates every panel via `evalLeaf`, reduces adjacent contiguous segments in a
balanced binary tree, and checks that the combined segment matches `[start, finish]`. -/
def reduceContiguousSegments {α β : Type}
    (evalLeaf : α → Option (PanelSeg β))
    (comb : β → β → Option β)
    (start finish : URat) (xs : List α) : Option β :=
  if start.valid && finish.valid then
    match treeReduceAux (combPanelSeg comb) 20 (mapLeafOption evalLeaf xs) with
    | none => none
    | some seg =>
        if URat.eqVal seg.lo start && URat.eqVal seg.hi finish then
          some seg.val
        else none
  else none

/-- Exact `Nat`-only midpoint `(a + b) / 2` and width `b - a` of `[a, b]`
(without `Nat.gcd`). -/
def midpointAndWidth (a b : URat) : URat × URat :=
  let mid : URat :=
    ⟨Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den),
      Nat.mul 2 (Nat.mul a.den b.den)⟩
  let width : URat :=
    ⟨Nat.sub (Nat.mul b.num a.den) (Nat.mul a.num b.den),
      Nat.mul a.den b.den⟩
  (mid, width)

/-- Checked outward `DInterval` enclosure of `prawitzCellJsquare rhoHi.toReal zetaLo.toReal`. -/
def cellJsquareDI (rhoHi zetaLo : URat) : Option DInterval :=
  if rhoHi.valid && zetaLo.valid &&
      URat.leVal ⟨1, 1⟩ rhoHi && URat.leVal zetaLo rhoHi then
    let rI := DInterval.ofURat rhoHi
    let zI := DInterval.ofURat zetaLo
    let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
    let c1 := DInterval.mul (DInterval.ofURat rSub1)
      (DInterval.add rI (DInterval.ofURat ⟨5, 3⟩))
    let c2 := DInterval.sub (DInterval.sq rI) (DInterval.sq zI)
    let lo := SInt.maxZero (SInt.min c1.lo c2.lo)
    let hi := SInt.maxZero (SInt.min c1.hi c2.hi)
    (DInterval.divNat ⟨lo, hi⟩ 36).letForce fun jsqI => some jsqI
  else none

/-- Whole-panel midpoint + second-derivative curvature upper bound combined with
Darboux `width * sup` (`min fullJet.v.hi (midJet.v.hi + w^2 * max(0, fullJet.dd.hi) / 24)`). -/
def quadPanelUpper (fullJet midJet : Jet2) (width : URat) : SInt :=
  let wI := DInterval.ofURat width
  let ddMax : DInterval := ⟨SInt.zero, SInt.maxZero fullJet.dd.hi⟩
  let curv := DInterval.divNat (DInterval.mul (DInterval.sq wI) ddMax) 24
  let midPlusCurv := SInt.add midJet.v.hi curv.hi
  let bestFactor := SInt.min fullJet.v.hi midPlusCurv
  (DInterval.mul wI ⟨SInt.zero, SInt.maxZero bestFactor⟩).hi

/-- Whole-panel derivative-free Darboux `width * max(0, supHi)` upper bound. -/
def darbouxSupUpper (supHi : SInt) (width : URat) : SInt :=
  let wI := DInterval.ofURat width
  (DInterval.mul wI ⟨SInt.zero, SInt.maxZero supHi⟩).hi

/-- Evaluates the chosen `SqChoiceMode` 2-jet directly (used at the panel midpoint
once the sign/cap guard has been certified across the full panel `[a, b]`). -/
def evalSqChoiceUnchecked (aJ bJ : Jet2) : SqChoiceMode → Jet2
  | .left => Jet2.sq aJ
  | .right => Jet2.sq bJ
  | .const cap => Jet2.const (DInterval.ofURat cap)

/-- Scalar `DInterval` evaluation of `SqChoiceMode` at the panel midpoint. -/
def evalSqChoiceDI (aI bI : DInterval) : SqChoiceMode → DInterval
  | .left => DInterval.sq aI
  | .right => DInterval.sq bI
  | .const cap => DInterval.ofURat cap

/-- Checked `SqChoiceMode` 2-jet evaluator on `[a, b]`, verifying `signI.hi ≤ 0` for
`.left`, `0 ≤ signI.lo` for `.right`, and `cap.valid` plus endpoint square bounds
`(aJ.v^2).hi ≤ cap.lo` and `(bJ.v^2).hi ≤ cap.lo` for `.const cap`. -/
def evalSqChoiceChecked (aJ bJ : Jet2) (signI : DInterval) (choice : SqChoiceMode) :
    Option Jet2 :=
  match choice with
  | .left =>
      if SInt.ble signI.hi SInt.zero then some (Jet2.sq aJ) else none
  | .right =>
      if SInt.ble SInt.zero signI.lo then some (Jet2.sq bJ) else none
  | .const cap =>
      if cap.valid then
        let capI := DInterval.ofURat cap
        if SInt.ble (DInterval.sq aJ.v).hi capI.lo &&
            SInt.ble (DInterval.sq bJ.v).hi capI.lo then
          some (Jet2.const capI)
        else none
      else none

/-- Sign-only guard for a second `SqChoiceMode` sum interval (avoiding recomputing `Jet2.sq`
once `evalSqChoiceChecked` has already verified `.const` endpoint square bounds). -/
def checkSqChoiceSignGuard (signI : DInterval) : SqChoiceMode → Bool
  | .left => SInt.ble signI.hi SInt.zero
  | .right => SInt.ble SInt.zero signI.lo
  | .const _ => true

/-- Checked 2-jet enclosure of `modulusModeMajorant` using a pre-verified `a0I`
enclosing `fourierProfileA0`. -/
def evalModulusJetWithA0Checked (a b rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (mode : ModulusMode) : Option Jet2 :=
  if a.valid && b.valid && rhoHi.valid && hHi.valid && c.valid &&
      URat.leVal ⟨1, 1⟩ rhoHi && mode.valid then
    match mode with
    | .one => some (Jet2.const (DInterval.ofNat 1))
    | .line =>
        let u := Jet2.scaleVar a b c
        let dURat : URat :=
          ⟨Nat.add (Nat.mul rhoHi.num hHi.den) (Nat.mul hHi.num rhoHi.den),
            Nat.mul rhoHi.den hHi.den⟩
        let dI := DInterval.ofURat dURat
        let coeffI := DInterval.mul (DInterval.mulNat 2 (DInterval.ofURat ⟨62, 625⟩)) dI
        let rad := Jet2.add
          (Jet2.sub (Jet2.const (DInterval.ofNat 1)) (Jet2.sq u))
          (Jet2.mul (Jet2.const coeffI) (Jet2.pow u 3))
        Jet2.sqrtChecked rad
    | .curve =>
        let u := Jet2.scaleVar a b c
        let dURat : URat :=
          ⟨Nat.add (Nat.mul rhoHi.num hHi.den) (Nat.mul hHi.num rhoHi.den),
            Nat.mul rhoHi.den hHi.den⟩
        let dI := DInterval.ofURat dURat
        let dSq := DInterval.sq dI
        let z := Jet2.mul (Jet2.const dI) u
        if SInt.ble (DInterval.ofNat 4).lo z.v.lo &&
            SInt.ble z.v.hi DInterval.twoPiLoVal && dSq.posGuard then
          match Jet2.sinCosChecked z with
          | none => none
          | some (_, cosZ) =>
              let coeffI := DInterval.divPos (DInterval.mulNat 2 a0I) dSq
              let rad := Jet2.sub (Jet2.const (DInterval.ofNat 1))
                (Jet2.mul (Jet2.const coeffI)
                  (Jet2.sub (Jet2.const (DInterval.ofNat 1)) cosZ))
              Jet2.sqrtChecked rad
        else none
    | .coord reSq =>
        let u := Jet2.scaleVar a b c
        if SInt.ble u.v.hi DInterval.pi.lo then
          match Jet2.sinCosChecked u with
          | none => none
          | some (_, co) =>
              let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
              let incCoeff := DInterval.divNat (DInterval.ofURat rSub1) 6
              let u3 := Jet2.pow u 3
              let inc := Jet2.mul (Jet2.const incCoeff) u3
              let re := Jet2.add co inc
              match evalSqChoiceChecked co re (DInterval.add co.v re.v) reSq with
              | none => none
              | some reSqJ =>
                  let imag := Jet2.mul (Jet2.const jsqI) (Jet2.sq u3)
                  Jet2.sqrtChecked (Jet2.add reSqJ imag)
        else none
  else none

/-- Scalar midpoint outward enclosure of `modulusModeMajorant` at `mid`. -/
def evalModulusMidWithA0Checked (mid rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (mode : ModulusMode) : Option DInterval :=
  if mid.valid && rhoHi.valid && hHi.valid && c.valid &&
      URat.leVal ⟨1, 1⟩ rhoHi && mode.valid then
    let mc : URat := ⟨Nat.mul mid.num c.num, Nat.mul mid.den c.den⟩
    let uI := DInterval.ofURat mc
    match mode with
    | .one => some (DInterval.ofNat 1)
    | .line =>
        let dURat : URat :=
          ⟨Nat.add (Nat.mul rhoHi.num hHi.den) (Nat.mul hHi.num rhoHi.den),
            Nat.mul rhoHi.den hHi.den⟩
        let dI := DInterval.ofURat dURat
        let coeffI := DInterval.mul (DInterval.mulNat 2 (DInterval.ofURat ⟨62, 625⟩)) dI
        let u2 := DInterval.sq uI
        let u3 := DInterval.mul u2 uI
        DInterval.sqrtCheckedPos
          (DInterval.add (DInterval.sub (DInterval.ofNat 1) u2) (DInterval.mul coeffI u3))
    | .curve =>
        let dURat : URat :=
          ⟨Nat.add (Nat.mul rhoHi.num hHi.den) (Nat.mul hHi.num rhoHi.den),
            Nat.mul rhoHi.den hHi.den⟩
        let dI := DInterval.ofURat dURat
        let dSq := DInterval.sq dI
        let zI := DInterval.mul dI uI
        if dSq.posGuard then
          match DInterval.sinCosChecked zI with
          | none => none
          | some (_, cosZ) =>
              let coeffI := DInterval.divPos (DInterval.mulNat 2 a0I) dSq
              DInterval.sqrtCheckedPos
                (DInterval.sub (DInterval.ofNat 1)
                  (DInterval.mul coeffI (DInterval.sub (DInterval.ofNat 1) cosZ)))
        else none
    | .coord reSq =>
        match DInterval.sinCosChecked uI with
        | none => none
        | some (_, co) =>
            let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
            let incCoeff := DInterval.divNat (DInterval.ofURat rSub1) 6
            let u2 := DInterval.sq uI
            let u3 := DInterval.mul u2 uI
            let re := DInterval.add co (DInterval.mul incCoeff u3)
            let reSqI := evalSqChoiceDI co re reSq
            let u6 := DInterval.sq u3
            DInterval.sqrtCheckedPos (DInterval.add reSqI (DInterval.mul jsqI u6))
  else none

/-- Standalone checked 2-jet enclosure of `modulusModeMajorant`. -/
def evalModulusJetChecked (a b rhoHi hHi c : URat) (jsqI : DInterval)
    (mode : ModulusMode) : Option Jet2 :=
  match DInterval.profileA0Checked with
  | none => none
  | some a0I => evalModulusJetWithA0Checked a b rhoHi hHi c jsqI a0I mode

/-- Triple `(S_n, m^n, g^n)` of 2-jets for `O(log n)` binary-exponentiation evaluation
of `prawitzGeomSum n M G = ∑_{j < n} M^j G^{n - 1 - j}`, `M^n`, and `G^n`. -/
structure GeomPowJet where
  s : Jet2
  mPow : Jet2
  gPow : Jet2

/-- Doubling step `k ↦ 2k`: `S_{2k} = (m^k + g^k) * S_k`. -/
def GeomPowJet.double (A : GeomPowJet) : GeomPowJet :=
  ⟨Jet2.mul (Jet2.add A.mPow A.gPow) A.s, Jet2.sq A.mPow, Jet2.sq A.gPow⟩

/-- Single increment `k ↦ k + 1`: `S_{k + 1} = m * S_k + g^k`. -/
def GeomPowJet.step (mJ gJ : Jet2) (A : GeomPowJet) : GeomPowJet :=
  ⟨Jet2.add (Jet2.mul mJ A.s) A.gPow, Jet2.mul mJ A.mPow, Jet2.mul gJ A.gPow⟩

/-- Geometric-only increment `k ↦ k + 1` updating `(s, gPow)` without `mPow` when `uTri` is skipped. -/
def GeomPowJet.stepSG (mJ gJ : Jet2) (A : GeomPowJet) : GeomPowJet :=
  ⟨Jet2.add (Jet2.mul mJ A.s) A.gPow, A.mPow, Jet2.mul gJ A.gPow⟩

/-- Binary-exponentiation `GeomPowJet` evaluator with structural fuel. -/
def geomPowJetAux (fuel : Nat) (mJ gJ : Jet2) (n : Nat) : GeomPowJet :=
  match fuel with
  | 0 =>
    ⟨Jet2.const DInterval.zero,
     Jet2.const (DInterval.ofNat 1),
     Jet2.const (DInterval.ofNat 1)⟩
  | fuel' + 1 =>
    if Nat.beq n 0 then
      ⟨Jet2.const DInterval.zero,
       Jet2.const (DInterval.ofNat 1),
       Jet2.const (DInterval.ofNat 1)⟩
    else if Nat.beq n 1 then
      ⟨Jet2.const (DInterval.ofNat 1), mJ, gJ⟩
    else
      let half := (geomPowJetAux fuel' mJ gJ (Nat.div n 2)).double
      if Nat.beq (Nat.mod n 2) 0 then half
      else GeomPowJet.step mJ gJ half

/-- `O(log n)` 2-jet evaluator for `(prawitzGeomSum n M G, M^n, G^n)`. -/
@[inline] def geomPowJet (mJ gJ : Jet2) (n : Nat) : GeomPowJet :=
  geomPowJetAux n mJ gJ n

/-- Scalar midpoint counterpart `(S_n, m^n, g^n)` of `GeomPowJet`. -/
structure GeomPowDI where
  s : DInterval
  mPow : DInterval
  gPow : DInterval

/-- Scalar midpoint doubling step `k ↦ 2k`. -/
def GeomPowDI.double (A : GeomPowDI) : GeomPowDI :=
  ⟨DInterval.mul (DInterval.add A.mPow A.gPow) A.s, DInterval.sq A.mPow, DInterval.sq A.gPow⟩

/-- Scalar midpoint increment step `k ↦ k + 1`. -/
def GeomPowDI.step (mI gI : DInterval) (A : GeomPowDI) : GeomPowDI :=
  ⟨DInterval.add (DInterval.mul mI A.s) A.gPow, DInterval.mul mI A.mPow, DInterval.mul gI A.gPow⟩

/-- Geometric-only scalar midpoint increment `k ↦ k + 1` updating `(s, gPow)` without `mPow`. -/
def GeomPowDI.stepSG (mI gI : DInterval) (A : GeomPowDI) : GeomPowDI :=
  ⟨DInterval.add (DInterval.mul mI A.s) A.gPow, A.mPow, DInterval.mul gI A.gPow⟩

/-- Binary-exponentiation `GeomPowDI` evaluator with structural fuel. -/
def geomPowDIAux (fuel : Nat) (mI gI : DInterval) (n : Nat) : GeomPowDI :=
  match fuel with
  | 0 => ⟨DInterval.zero, DInterval.ofNat 1, DInterval.ofNat 1⟩
  | fuel' + 1 =>
    if Nat.beq n 0 then
      ⟨DInterval.zero, DInterval.ofNat 1, DInterval.ofNat 1⟩
    else if Nat.beq n 1 then
      ⟨DInterval.ofNat 1, mI, gI⟩
    else
      let half := (geomPowDIAux fuel' mI gI (Nat.div n 2)).double
      if Nat.beq (Nat.mod n 2) 0 then half
      else GeomPowDI.step mI gI half

/-- `O(log n)` scalar midpoint evaluator for `(prawitzGeomSum n m g, m^n, g^n)`. -/
@[inline] def geomPowDI (mI gI : DInterval) (n : Nat) : GeomPowDI :=
  geomPowDIAux n mI gI n

/-- Direct product-quadrature upper bound for `fA * fB` on `[a, b]` using upper-only
`DInterval.mulHi` endpoints for `(Jet2.mul A B).v.hi` and `(Jet2.mul A B).dd.hi`,
avoiding unused first-derivative and lower-endpoint products. -/
def quadMulUpper (A B : Jet2) (midVal : DInterval) (wHiMag wSqDiv24HiMag : Nat) : SInt :=
  let vHi := DInterval.mulHi A.v B.v
  let adbdHi := DInterval.mulHi A.d B.d
  let ddHi := SInt.add
    (SInt.add (DInterval.mulHi A.dd B.v) ⟨adbdHi.neg, Nat.mul 2 adbdHi.mag⟩)
    (DInterval.mulHi A.v B.dd)
  let ddPosMag := (SInt.maxZero ddHi).mag
  let curvMag := scaleCeil (Nat.mul wSqDiv24HiMag ddPosMag)
  let midPlusCurv := SInt.add midVal.hi ⟨false, curvMag⟩
  let best := SInt.min vHi midPlusCurv
  let bestMag := (SInt.maxZero best).mag
  ⟨false, scaleCeil (Nat.mul wHiMag bestMag)⟩

/-- Builds the full-panel smooth low-panel base 2-jets `(mJ, kJ, corrJ, errJ, gJ)` on `[L, R]`,
enforcing BOTH the `u^{-3}`-divided sign check and the direct sum sign check on `errSq`. -/
def buildLowFullJets (L R rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (modMode : ModulusMode) (kerMode : KernelMode) (errSq : SqChoiceMode) :
    Option (Jet2 × Jet2 × Jet2 × Jet2 × Jet2) :=
  match evalModulusJetWithA0Checked L R rhoHi hHi c jsqI a0I modMode,
      Jet2.kernelModeChecked L R kerMode,
      Jet2.kernelNormalCorrChecked L R,
      Jet2.cosSubGaussianChecked L R c with
  | some mJ, some kJ, some corrJ, some (diffJ, divCube) =>
      let u := Jet2.scaleVar L R c
      let u2Half := Jet2.divNat (Jet2.sq u) 2
      match Jet2.expNegUnitChecked u2Half with
      | none => none
      | some gJ =>
          let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
          let deltaDiv6 := DInterval.divNat (DInterval.ofURat rSub1) 6
          let u3 := Jet2.pow u 3
          let incJ := Jet2.mul (Jet2.const deltaDiv6) u3
          let shiftJ := Jet2.add diffJ incJ
          let errOrder := DInterval.add divCube deltaDiv6
          let directSum := DInterval.add diffJ.v shiftJ.v
          if checkSqChoiceSignGuard directSum errSq then
            match evalSqChoiceChecked diffJ shiftJ errOrder errSq with
            | none => none
            | some errSqJ =>
                let imagJ := Jet2.mul (Jet2.const jsqI) (Jet2.sq u3)
                match Jet2.sqrtChecked (Jet2.add errSqJ imagJ) with
                | none => none
                | some errJ => some (mJ, kJ, corrJ, errJ, gJ)
          else none
  | _, _, _, _ => none

/-- Builds the scalar midpoint enclosures `(mI, kI, corrI, errI, gI)` at `mid`
(requiring zero derivative propagation at the midpoint). -/
def buildLowMidVals (mid rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (modMode : ModulusMode) (kerMode : KernelMode) (errSq : SqChoiceMode) :
    Option (DInterval × DInterval × DInterval × DInterval × DInterval) :=
  if errSq.valid then
    match evalModulusMidWithA0Checked mid rhoHi hHi c jsqI a0I modMode,
        DInterval.kernelModeMidChecked mid kerMode,
        DInterval.kernelNormalCorrMidChecked mid,
        DInterval.cosSubGaussianMidChecked mid c with
    | some mI, some kI, some corrI, some diffI =>
        let mc : URat := ⟨Nat.mul mid.num c.num, Nat.mul mid.den c.den⟩
        let uI := DInterval.ofURat mc
        let u2 := DInterval.sq uI
        let u2Half := DInterval.divNat u2 2
        match DInterval.expNegUnitChecked u2Half with
        | none => none
        | some gI =>
            let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
            let deltaDiv6 := DInterval.divNat (DInterval.ofURat rSub1) 6
            let u3 := DInterval.mul u2 uI
            let shiftI := DInterval.add diffI (DInterval.mul deltaDiv6 u3)
            let errSqI := evalSqChoiceDI diffI shiftI errSq
            let u6 := DInterval.sq u3
            match DInterval.sqrtCheckedPos (DInterval.add errSqI (DInterval.mul jsqI u6)) with
            | none => none
            | some errI => some (mI, kI, corrI, errI, gI)
    | _, _, _, _ => none
  else none

/-- Sliding 3-window `(v^{n-2}, v^{n-1}, v^n)` (active for `2 ≤ n`) for `O(1)` scalar
power stepping without `Jet2.mul` derivative wrapping. -/
structure ScalarPow3 where
  vn2 : DInterval
  vn1 : DInterval
  vn : DInterval

/-- Initializes `ScalarPow3` at exponent `n` via `O(log n)` `DInterval.pow`. -/
def ScalarPow3.ofNat (v : DInterval) (n : Nat) : ScalarPow3 :=
  let p2 := DInterval.pow v (Nat.sub n 2)
  let p1 := DInterval.mul p2 v
  ⟨p2, p1, DInterval.mul p1 v⟩

/-- Advances `ScalarPow3` from `k` to `k + 1` in a single `DInterval.mul`. -/
def ScalarPow3.step (v : DInterval) (P : ScalarPow3) (k : Nat) : ScalarPow3 :=
  if Nat.beq k 0 then ⟨DInterval.zero, DInterval.zero, v⟩
  else if Nat.beq k 1 then ⟨DInterval.ofNat 1, v, DInterval.mul v v⟩
  else ⟨P.vn1, P.vn, DInterval.mul v P.vn⟩

/-- Builds the `n`-th power 2-jet `A^n` directly from `P : ScalarPow3` and
pre-squared `adSq = DInterval.sq A.d`. -/
def Jet2.powFromPowers (A : Jet2) (adSq : DInterval) (n : Nat) (P : ScalarPow3) : Jet2 :=
  if Nat.beq n 0 then Jet2.const (DInterval.ofNat 1)
  else if Nat.beq n 1 then A
  else
    let nVn1 := DInterval.mulNat n P.vn1
    ⟨P.vn,
     DInterval.mul nVn1 A.d,
     DInterval.add
       (DInterval.mul (DInterval.mulNat (Nat.mul n (Nat.sub n 1)) P.vn2) adSq)
       (DInterval.mul nVn1 A.dd)⟩

/-- State carried across contiguous `n` steps in `evalLowGeomOnlySteppedAux`. -/
structure LowGeomStepState where
  sF : Jet2
  gPowF : Jet2
  gP : ScalarPow3
  gpM : GeomPowDI

/-- State carried across contiguous `n` steps in `evalLowSmoothSteppedAux`. -/
structure LowSmoothStepState where
  gpF : GeomPowJet
  gpM : GeomPowDI

/-- State carried across contiguous `n` steps in `evalHighSmoothSteppedAux`. -/
structure HighStepState where
  mPowF : Jet2
  mP : ScalarPow3
  mPowM : DInterval

/-- Geometric-only fast path `(uGeom, uNorm)` across `ns` when `uGeom` dominates `uTri`
(skipping `mPow` updates and `uTri` quadrature calls, and stepping `gPow` via `ScalarPow3`). -/
def evalLowGeomOnlySteppedAux (mFull gFull kErrFull corrFull : Jet2) (gdSq : DInterval)
    (mMid gMid kErrMid corrMid : DInterval)
    (wHiMag wSqDiv24HiMag : Nat)
    (curN : Nat) (st : LowGeomStepState) :
    List Nat → List (SInt × SInt)
  | [] => []
  | n :: rest =>
      let st' : LowGeomStepState :=
        if Nat.beq n curN then st
        else if !Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1) then
          let gP1 := ScalarPow3.step gFull.v st.gP curN
          ⟨Jet2.add (Jet2.mul mFull st.sF) st.gPowF,
           Jet2.powFromPowers gFull gdSq n gP1,
           gP1,
           GeomPowDI.stepSG mMid gMid st.gpM⟩
        else
          let gp := geomPowJet mFull gFull n
          let gP1 := ScalarPow3.ofNat gFull.v n
          ⟨gp.s, Jet2.powFromPowers gFull gdSq n gP1, gP1, geomPowDI mMid gMid n⟩
      let mGeom := DInterval.mul kErrMid st'.gpM.s
      let mNorm := DInterval.mul corrMid st'.gpM.gPow
      let uGeom := quadMulUpper kErrFull st'.sF mGeom wHiMag wSqDiv24HiMag
      let uNorm := quadMulUpper corrFull st'.gPowF mNorm wHiMag wSqDiv24HiMag
      (uGeom, uNorm) ::
        evalLowGeomOnlySteppedAux mFull gFull kErrFull corrFull gdSq
          mMid gMid kErrMid corrMid wHiMag wSqDiv24HiMag n st' rest

/-- Evaluates `(min uGeom uTri, uNorm)` across `ns` using `O(log n)` binary-exponentiation
anchors (`geomPowJet` / `geomPowDI`) with periodic `mod 64` re-anchoring and 1-step
contiguous increments. -/
def evalLowSmoothSteppedAux (mFull gFull kFull kErrFull corrFull : Jet2)
    (mMid gMid kMid kErrMid corrMid : DInterval)
    (wHiMag wSqDiv24HiMag : Nat)
    (curN : Nat) (st : LowSmoothStepState) :
    List Nat → List (SInt × SInt)
  | [] => []
  | n :: rest =>
      let st' : LowSmoothStepState :=
        if Nat.beq n curN then st
        else if !Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1) then
          ⟨GeomPowJet.step mFull gFull st.gpF, GeomPowDI.step mMid gMid st.gpM⟩
        else
          ⟨geomPowJet mFull gFull n, geomPowDI mMid gMid n⟩
      let mGeom := DInterval.mul kErrMid st'.gpM.s
      let mTri := DInterval.mul kMid (DInterval.add st'.gpM.mPow st'.gpM.gPow)
      let mNorm := DInterval.mul corrMid st'.gpM.gPow
      let uGeom := quadMulUpper kErrFull st'.gpF.s mGeom wHiMag wSqDiv24HiMag
      let uTri := quadMulUpper kFull (Jet2.add st'.gpF.mPow st'.gpF.gPow) mTri wHiMag wSqDiv24HiMag
      let uNorm := quadMulUpper corrFull st'.gpF.gPow mNorm wHiMag wSqDiv24HiMag
      let uLow := SInt.min uGeom uTri
      (uLow, uNorm) ::
        evalLowSmoothSteppedAux mFull gFull kFull kErrFull corrFull
          mMid gMid kMid kErrMid corrMid wHiMag wSqDiv24HiMag n st' rest

/-- Derivative-free Darboux fallback across `ns` for a low panel when `smooth = none`. -/
def evalLowDarbouxForNs (kSup corrSup gI : DInterval) (width : URat) :
    List Nat → List (SInt × SInt)
  | [] => []
  | n :: rest =>
      let gpI := DInterval.pow gI n
      let triSup := (DInterval.mul kSup (DInterval.add (DInterval.ofNat 1) gpI)).hi
      let normSup := (DInterval.mul corrSup gpI).hi
      (darbouxSupUpper triSup width, darbouxSupUpper normSup width) ::
        evalLowDarbouxForNs kSup corrSup gI width rest

/-- Evaluates a single `PrawitzLowPanelSpec` for all `n ∈ ns` using pre-verified `a0I`. -/
def evalLowPanelWithA0Checked (ns : List Nat) (rhoHi hHi c : URat)
    (jsqI a0I : DInterval) (spec : PrawitzLowPanelSpec) :
    Option (List (SInt × SInt)) :=
  let a := spec.tL
  let b := spec.tR
  if spec.valid && a.pos && b.valid && rhoHi.valid && hHi.valid && c.valid &&
      URat.leVal ⟨1, 1⟩ rhoHi && URat.ltVal a b && URat.ltVal b ⟨1, 1⟩ then
    let mw := midpointAndWidth a b
    let mid := mw.1
    let width := mw.2
    match spec.smooth with
    | some (modMode, kerMode, errSq) =>
        match ns with
        | [] => some []
        | n0 :: _ =>
            match buildLowFullJets a b rhoHi hHi c jsqI a0I modMode kerMode errSq,
                buildLowMidVals mid rhoHi hHi c jsqI a0I modMode kerMode errSq with
            | some (mFull, kFull, corrFull, errFull, gFull),
                some (mMid, kMid, corrMid, errMid, gMid) =>
                let wHiMag := (SInt.maxZero (DInterval.ofURat width).hi).mag
                let wSqDiv24HiMag := natDivCeil (scaleCeil (Nat.mul wHiMag wHiMag)) 24
                let kErrFull := Jet2.mul kFull errFull
                let kErrMid := DInterval.mul kMid errMid
                let gpF0 := geomPowJet mFull gFull n0
                let gpM0 := geomPowDI mMid gMid n0
                if SInt.ble (DInterval.mulNat 64 kErrMid).hi kMid.lo then
                  let gdSq := DInterval.sq gFull.d
                  let gP0 := ScalarPow3.ofNat gFull.v n0
                  let gPow0 := Jet2.powFromPowers gFull gdSq n0 gP0
                  some (evalLowGeomOnlySteppedAux mFull gFull kErrFull corrFull gdSq
                    mMid gMid kErrMid corrMid wHiMag wSqDiv24HiMag
                    n0 ⟨gpF0.s, gPow0, gP0, gpM0⟩ ns)
                else
                  some (evalLowSmoothSteppedAux mFull gFull kFull kErrFull corrFull
                    mMid gMid kMid kErrMid corrMid wHiMag wSqDiv24HiMag
                    n0 ⟨gpF0, gpM0⟩ ns)
            | _, _ => none
    | none =>
        match Jet2.kernelModeChecked a b .exact,
            Jet2.kernelNormalCorrChecked a b,
            DInterval.expNegUnitChecked
              (DInterval.divNat (DInterval.sq (Jet2.scaleVar a b c).v) 2) with
        | some kFull, some corrFull, some gI =>
            some (evalLowDarbouxForNs kFull.v corrFull.v gI width ns)
        | _, _, _ => none
  else none

/-- Standalone checked evaluator for a single `PrawitzLowPanelSpec` across `ns`. -/
def evalLowPanelChecked (ns : List Nat) (rhoHi hHi c : URat) (jsqI : DInterval)
    (spec : PrawitzLowPanelSpec) : Option (List (SInt × SInt)) :=
  match DInterval.profileA0Checked with
  | none => none
  | some a0I => evalLowPanelWithA0Checked ns rhoHi hHi c jsqI a0I spec

/-- Evaluates smooth high-panel quadrature bounds across `ns` using `ScalarPow3` +
`Jet2.powFromPowers` with `mod 64` re-anchoring. -/
def evalHighSmoothSteppedAux (mFull kFull : Jet2) (mdSq : DInterval) (mMid kMid : DInterval)
    (wHiMag wSqDiv24HiMag : Nat) (curN : Nat) (st : HighStepState) :
    List Nat → List SInt
  | [] => []
  | n :: rest =>
      let st' : HighStepState :=
        if Nat.beq n curN then st
        else if !Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1) then
          let mP1 := ScalarPow3.step mFull.v st.mP curN
          ⟨Jet2.powFromPowers mFull mdSq n mP1, mP1, DInterval.mul mMid st.mPowM⟩
        else
          let mP1 := ScalarPow3.ofNat mFull.v n
          ⟨Jet2.powFromPowers mFull mdSq n mP1, mP1, DInterval.pow mMid n⟩
      let mV := DInterval.mul kMid st'.mPowM
      quadMulUpper kFull st'.mPowF mV wHiMag wSqDiv24HiMag ::
        evalHighSmoothSteppedAux mFull kFull mdSq mMid kMid wHiMag wSqDiv24HiMag n st' rest

/-- Evaluates a single `PrawitzHighPanelSpec` for all `n ∈ ns` using pre-verified `a0I`. -/
def evalHighPanelWithA0Checked (ns : List Nat) (rhoHi hHi c : URat)
    (jsqI a0I : DInterval) (spec : PrawitzHighPanelSpec) :
    Option (List SInt) :=
  let a := spec.tL
  let b := spec.tR
  if spec.valid && a.pos && b.valid && rhoHi.valid && hHi.valid && c.valid &&
      URat.leVal ⟨1, 1⟩ rhoHi && URat.ltVal a b && URat.ltVal b ⟨1, 1⟩ then
    let mw := midpointAndWidth a b
    let mid := mw.1
    let width := mw.2
    match spec.smooth with
    | some (modMode, kerMode) =>
        match ns with
        | [] => some []
        | n0 :: _ =>
            match evalModulusJetWithA0Checked a b rhoHi hHi c jsqI a0I modMode,
                Jet2.kernelModeChecked a b kerMode,
                evalModulusMidWithA0Checked mid rhoHi hHi c jsqI a0I modMode,
                DInterval.kernelModeMidChecked mid kerMode with
            | some mFull, some kFull, some mMid, some kMid =>
                let wHiMag := (SInt.maxZero (DInterval.ofURat width).hi).mag
                let wSqDiv24HiMag := natDivCeil (scaleCeil (Nat.mul wHiMag wHiMag)) 24
                let mdSq := DInterval.sq mFull.d
                let mP0 := ScalarPow3.ofNat mFull.v n0
                let st0 : HighStepState :=
                  ⟨Jet2.powFromPowers mFull mdSq n0 mP0, mP0, DInterval.pow mMid n0⟩
                some (evalHighSmoothSteppedAux mFull kFull mdSq mMid kMid wHiMag wSqDiv24HiMag
                  n0 st0 ns)
            | _, _, _, _ => none
    | none =>
        match Jet2.kernelModeChecked a b .exact with
        | none => none
        | some kFull =>
            let uHigh := darbouxSupUpper kFull.v.hi width
            some (ns.map fun _ => uHigh)
  else none

/-- Standalone checked evaluator for a single `PrawitzHighPanelSpec` across `ns`. -/
def evalHighPanelChecked (ns : List Nat) (rhoHi hHi c : URat) (jsqI : DInterval)
    (spec : PrawitzHighPanelSpec) : Option (List SInt) :=
  match DInterval.profileA0Checked with
  | none => none
  | some a0I => evalHighPanelWithA0Checked ns rhoHi hHi c jsqI a0I spec

/-- Pointwise `SInt` pair-vector addition. -/
def addLowVec : List (SInt × SInt) → List (SInt × SInt) → Option (List (SInt × SInt))
  | [], [] => some []
  | p :: as, q :: bs =>
      match addLowVec as bs with
      | none => none
      | some rest => some ((SInt.add p.1 q.1, SInt.add p.2 q.2) :: rest)
  | _, _ => none

/-- Pointwise `SInt` vector addition. -/
def addHighVec : List SInt → List SInt → Option (List SInt)
  | [], [] => some []
  | a :: as, b :: bs =>
      match addHighVec as bs with
      | none => none
      | some rest => some (SInt.add a b :: rest)
  | _, _ => none

/-- Evaluates and reduces a contiguous ordered partition `lowPanels` of `[eps, tau]`
in a balanced binary tree using pre-verified `a0I`. -/
def checkLowPanelsWithA0 (ns : List Nat) (rhoHi hHi c eps tau : URat)
    (jsqI a0I : DInterval) (panels : List PrawitzLowPanelSpec) :
    Option (List (SInt × SInt)) :=
  reduceContiguousSegments
    (fun p =>
      match evalLowPanelWithA0Checked ns rhoHi hHi c jsqI a0I p with
      | none => none
      | some v => some ⟨p.tL, p.tR, v⟩)
    addLowVec eps tau panels

/-- Standalone checked low-panel partition evaluator on `[eps, tau]`. -/
def checkLowPanels (ns : List Nat) (rhoHi hHi c eps tau : URat)
    (jsqI : DInterval) (panels : List PrawitzLowPanelSpec) :
    Option (List (SInt × SInt)) :=
  match DInterval.profileA0Checked with
  | none => none
  | some a0I => checkLowPanelsWithA0 ns rhoHi hHi c eps tau jsqI a0I panels

/-- Evaluates and reduces a contiguous ordered partition `highPanels` of
`[tau, finish]` in a balanced binary tree using pre-verified `a0I`. -/
def checkHighPanelsWithA0 (ns : List Nat) (rhoHi hHi c tau finish : URat)
    (jsqI a0I : DInterval) (panels : List PrawitzHighPanelSpec) :
    Option (List SInt) :=
  reduceContiguousSegments
    (fun p =>
      match evalHighPanelWithA0Checked ns rhoHi hHi c jsqI a0I p with
      | none => none
      | some v => some ⟨p.tL, p.tR, v⟩)
    addHighVec tau finish panels

/-- Standalone checked high-panel partition evaluator on `[tau, finish]`. -/
def checkHighPanels (ns : List Nat) (rhoHi hHi c tau finish : URat)
    (jsqI : DInterval) (panels : List PrawitzHighPanelSpec) :
    Option (List SInt) :=
  match DInterval.profileA0Checked with
  | none => none
  | some a0I => checkHighPanelsWithA0 ns rhoHi hHi c tau finish jsqI a0I panels

/-- Pure `Nat` cross-multiplied admissibility check for
`zetaLo ≤ max hLo (max (2 / hHi - rhoHi) betaHiLo)` (rewriting `zetaLo ≤ 2 / hHi - rhoHi`
for `hHi > 0` as `hHi * (zetaLo + rhoHi) ≤ 2` without subtraction). -/
def checkZetaLoAdmissible (rhoHi betaHiLo hLo hHi zetaLo : URat) : Bool :=
  URat.leVal zetaLo hLo || URat.leVal zetaLo betaHiLo ||
    Nat.ble
      (Nat.mul hHi.num
        (Nat.add (Nat.mul zetaLo.num rhoHi.den) (Nat.mul rhoHi.num zetaLo.den)))
      (Nat.mul 2 (Nat.mul hHi.den (Nat.mul zetaLo.den rhoHi.den)))

/-- Pure `Nat` cross-multiplied quadratic certificate for `betaHiLo ≤ surrogateB rhoHi`
(`betaHiLo^2 + rhoHi * betaHiLo ≤ 2`). -/
def checkBetaHiLoQuad (rhoHi betaHiLo : URat) : Bool :=
  rhoHi.valid && betaHiLo.valid &&
    Nat.ble
      (Nat.add (Nat.mul (Nat.mul betaHiLo.num betaHiLo.num) rhoHi.den)
        (Nat.mul (Nat.mul rhoHi.num betaHiLo.num) betaHiLo.den))
      (Nat.mul (Nat.mul 2 (Nat.mul betaHiLo.den betaHiLo.den)) rhoHi.den)

/-- Exact `Nat`-only squared score inequality `n * max(0, totalHi)^2 < (target * rhoLo)^2`
with zero `√n` rounding loss (`prawitzGridScaleSq = (2^60)^2`). -/
def checkScoreSqLt (n : Nat) (totalHi : SInt) (rhoLo target : URat) : Bool :=
  if rhoLo.pos && target.pos then
    let m := (SInt.maxZero totalHi).mag
    let mSq := Nat.mul m m
    let tDenSq := Nat.mul target.den target.den
    let rDenSq := Nat.mul rhoLo.den rhoLo.den
    let lhs := Nat.mul n (Nat.mul mSq (Nat.mul tDenSq rDenSq))
    let tNumSq := Nat.mul target.num target.num
    let rNumSq := Nat.mul rhoLo.num rhoLo.num
    let rhs := Nat.mul (Nat.mul tNumSq rNumSq) prawitzGridScaleSq
    Nat.ble (Nat.succ lhs) rhs
  else false

/-- Checks the 7-term endpoint-split total against `target` for every `n ∈ ns`. -/
def checkCellTotalsForNs (rhoLo rhoHi c tau eps target : URat) (endN endH : SInt) :
    List Nat → List (SInt × SInt) → List SInt → Bool
  | [], [], [] => true
  | n :: nsRest, lowPair :: lowRest, highSum :: highRest =>
      (match endpointLUpperChecked n rhoHi c eps,
          sharpenedTailUpperChecked n c tau with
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
        checkCellTotalsForNs rhoLo rhoHi c tau eps target endN endH
          nsRest lowRest highRest
  | _, _, _ => false

/-- Complete executable verifier for a single `PrawitzHCellSpec` across all `n ∈ ns`. -/
def checkHCellSpec (ns : List Nat) (rhoLo rhoHi betaHiLo eps target : URat)
    (cell : PrawitzHCellSpec) : Bool :=
  !ns.isEmpty && allBoolList (fun n => Nat.ble 1 n) ns &&
    rhoLo.valid && rhoHi.valid && betaHiLo.valid && eps.pos && target.pos &&
    URat.ltVal eps ⟨1, 1⟩ &&
    URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi &&
    checkBetaHiLoQuad rhoHi betaHiLo &&
    cell.hLo.pos && cell.hHi.valid &&
    URat.leVal cell.hLo cell.hHi && URat.leVal cell.hHi ⟨1, 1⟩ &&
    cell.zetaLo.valid && URat.leVal cell.zetaLo rhoHi &&
    checkZetaLoAdmissible rhoHi betaHiLo cell.hLo cell.hHi cell.zetaLo &&
    cell.c.pos && cell.tau.pos && URat.ltVal cell.tau ⟨1, 1⟩ &&
    URat.leVal eps cell.tau &&
    allBoolList PrawitzLowPanelSpec.valid cell.lowPanels &&
    allBoolList PrawitzHighPanelSpec.valid cell.highPanels &&
    (let oneSubEps : URat := ⟨Nat.sub eps.den eps.num, eps.den⟩
     URat.leVal cell.tau oneSubEps &&
       match cellJsquareDI rhoHi cell.zetaLo,
           DInterval.profileA0Checked,
           endpointNUpperChecked eps,
           endpointHUpperChecked eps with
       | some jsqI, some a0I, some endN, some endH =>
           match checkLowPanelsWithA0 ns rhoHi cell.hHi cell.c eps cell.tau
               jsqI a0I cell.lowPanels,
               checkHighPanelsWithA0 ns rhoHi cell.hHi cell.c cell.tau oneSubEps
                 jsqI a0I cell.highPanels with
           | some lowTotals, some highTotals =>
               checkCellTotalsForNs rhoLo rhoHi cell.c cell.tau eps target
                 endN endH ns lowTotals highTotals
           | _, _ => false
       | _, _, _, _ => false)

/-- Strip-level header check (verifying strip `URat` validity, `1 ≤ rhoLo ≤ rhoHi`,
`betaHiLo^2 + rhoHi * betaHiLo ≤ 2`, and contiguous `Hstar` cell coverage of
`[betaHiLo, 1]`). -/
def checkRhoStripHeader (ns : List Nat) (eps target : URat)
    (strip : PrawitzRhoStripSpec) : Bool :=
  !ns.isEmpty && allBoolList (fun n => Nat.ble 1 n) ns &&
    eps.pos && target.pos &&
    strip.rhoLo.valid && strip.rhoHi.valid && strip.betaHiLo.valid &&
    URat.leVal ⟨1, 1⟩ strip.rhoLo && URat.leVal strip.rhoLo strip.rhoHi &&
    checkBetaHiLoQuad strip.rhoHi strip.betaHiLo &&
    checkContiguousURatCover PrawitzHCellSpec.hLo PrawitzHCellSpec.hHi
      strip.betaHiLo ⟨1, 1⟩ strip.cells

/-- Complete executable verifier for a closed `ρ`-strip (`PrawitzRhoStripSpec`). -/
def checkRhoStripSpec (ns : List Nat) (eps target : URat)
    (strip : PrawitzRhoStripSpec) : Bool :=
  checkRhoStripHeader ns eps target strip &&
    allBoolList
      (checkHCellSpec ns strip.rhoLo strip.rhoHi strip.betaHiLo eps target)
      strip.cells

/-- Cover-level header check (verifying `ns`, `rhoStart`, `rhoEnd`, `eps`, `target`
validity and contiguous `ρ`-strip coverage of `[rhoStart, rhoEnd]`). -/
def checkCoverHeader (cover : PrawitzCoverSpec) : Bool :=
  !cover.ns.isEmpty && allBoolList (fun n => Nat.ble 1 n) cover.ns &&
    cover.rhoStart.valid && cover.rhoEnd.valid &&
    cover.eps.pos && cover.target.pos &&
    URat.leVal ⟨1, 1⟩ cover.rhoStart && URat.leVal cover.rhoStart cover.rhoEnd &&
    checkContiguousURatCover PrawitzRhoStripSpec.rhoLo PrawitzRhoStripSpec.rhoHi
      cover.rhoStart cover.rhoEnd cover.strips

/-- Complete executable verifier for a multi-strip cover (`PrawitzCoverSpec`). -/
def checkCoverSpec (cover : PrawitzCoverSpec) : Bool :=
  checkCoverHeader cover &&
    allBoolList (checkRhoStripSpec cover.ns cover.eps cover.target) cover.strips

/-! ### 1.1 Modular 16-Panel Chunk Evaluators for Bounded-Memory Kernel Reduction -/

/-- Structural 1-step prefix extraction on `List α`. -/
def takePanels {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | Nat.succ n, x :: rest => x :: takePanels n rest

/-- Structural 1-step prefix removal on `List α`. -/
def dropPanels {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | Nat.succ n, _ :: rest => dropPanels n rest

/-- Iterated `16`-panel prefix removal (`iterDrop16 0 xs = xs`,
`iterDrop16 (k + 1) xs = dropPanels 16 (iterDrop16 k xs)`). -/
def iterDrop16 {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | Nat.succ k, xs => dropPanels 16 (iterDrop16 k xs)

/-- Four passes of `pairReduceAux comb none`, reducing up to `16` leaves to a single
1-element `Option` list while commuting with `treeReduceAux comb 20`. -/
def pairReduce4 {α : Type} (comb : α → α → Option α) (xs : List (Option α)) :
    List (Option α) :=
  pairReduceAux comb none
    (pairReduceAux comb none
      (pairReduceAux comb none
        (pairReduceAux comb none xs)))

/-- Named leaf evaluator matching `checkLowPanelsWithA0` definitionally. -/
def lowPanelLeaf (ns : List Nat) (rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (p : PrawitzLowPanelSpec) : Option (PanelSeg (List (SInt × SInt))) :=
  match evalLowPanelWithA0Checked ns rhoHi hHi c jsqI a0I p with
  | none => none
  | some v => some ⟨p.tL, p.tR, v⟩

/-- Named leaf evaluator matching `checkHighPanelsWithA0` definitionally. -/
def highPanelLeaf (ns : List Nat) (rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (p : PrawitzHighPanelSpec) : Option (PanelSeg (List SInt)) :=
  match evalHighPanelWithA0Checked ns rhoHi hHi c jsqI a0I p with
  | none => none
  | some v => some ⟨p.tL, p.tR, v⟩

/-- Evaluates and reduces the `k`-th `16`-panel slice of `lowPanels`. -/
def evalLowChunk16 (ns : List Nat) (rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (k : Nat) (panels : List PrawitzLowPanelSpec) :
    List (Option (PanelSeg (List (SInt × SInt)))) :=
  pairReduce4 (combPanelSeg addLowVec)
    (mapLeafOption (lowPanelLeaf ns rhoHi hHi c jsqI a0I)
      (takePanels 16 (iterDrop16 k panels)))

/-- Evaluates and reduces the `k`-th `16`-panel slice of `highPanels`. -/
def evalHighChunk16 (ns : List Nat) (rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (k : Nat) (panels : List PrawitzHighPanelSpec) :
    List (Option (PanelSeg (List SInt))) :=
  pairReduce4 (combPanelSeg addHighVec)
    (mapLeafOption (highPanelLeaf ns rhoHi hHi c jsqI a0I)
      (takePanels 16 (iterDrop16 k panels)))

/-- Pre-evaluated `2^60` outward interval for `fourierProfileA0` (verified once via
`prawitzProfileA0Checked_eq` so individual cells do not re-evaluate `sinCosChecked 4`). -/
def prawitzProfileA0Val : DInterval :=
  ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩

/-- Pre-evaluated `2^60` outward cap for `prawitzEndpointN (1 / 1024)` (verified once via
`prawitzDefaultEndN_eq`). -/
def prawitzDefaultEndNVal : SInt :=
  ⟨false, 1127627015668803⟩

/-- Pre-evaluated `2^60` outward cap for `prawitzEndpointH (1 / 1024)` (verified once via
`prawitzDefaultEndH_eq`). -/
def prawitzDefaultEndHVal : SInt :=
  ⟨false, 550880233697⟩

/-- Reduces pre-evaluated `16`-panel segment chunks in a shallow segment tree and checks
endpoint seams `[start, finish]` (matching `reduceContiguousSegments` after `pairReduce4`). -/
def finishPanelChunks {β : Type} (comb : β → β → Option β)
    (start finish : URat) (chunks : List (Option (PanelSeg β))) : Option β :=
  if start.valid && finish.valid then
    match treeReduceAux (combPanelSeg comb) 16 chunks with
    | none => none
    | some seg =>
        if URat.eqVal seg.lo start && URat.eqVal seg.hi finish then
          some seg.val
        else none
  else none

/-- Completes cell verification from pre-reduced 16-panel segment chunks `lowChunks` and
`highChunks`, performing scalar header/validity checks, shallow segment-tree merges
(`finishPanelChunks`), and `checkCellTotalsForNs`. -/
def checkHCellHeaderAndFinish
    (ns : List Nat) (rhoLo rhoHi betaHiLo eps target : URat)
    (cell : PrawitzHCellSpec) (endN endH : SInt)
    (lowChunks : List (Option (PanelSeg (List (SInt × SInt)))))
    (highChunks : List (Option (PanelSeg (List SInt)))) : Bool :=
  !ns.isEmpty && allBoolList (fun n => Nat.ble 1 n) ns &&
    rhoLo.valid && rhoHi.valid && betaHiLo.valid && eps.pos && target.pos &&
    URat.ltVal eps ⟨1, 1⟩ &&
    URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi &&
    checkBetaHiLoQuad rhoHi betaHiLo &&
    cell.hLo.pos && cell.hHi.valid &&
    URat.leVal cell.hLo cell.hHi && URat.leVal cell.hHi ⟨1, 1⟩ &&
    cell.zetaLo.valid && URat.leVal cell.zetaLo rhoHi &&
    checkZetaLoAdmissible rhoHi betaHiLo cell.hLo cell.hHi cell.zetaLo &&
    cell.c.pos && cell.tau.pos && URat.ltVal cell.tau ⟨1, 1⟩ &&
    URat.leVal eps cell.tau &&
    allBoolList PrawitzLowPanelSpec.valid cell.lowPanels &&
    allBoolList PrawitzHighPanelSpec.valid cell.highPanels &&
    (let oneSubEps : URat := ⟨Nat.sub eps.den eps.num, eps.den⟩
     URat.leVal cell.tau oneSubEps &&
       match finishPanelChunks addLowVec eps cell.tau lowChunks,
           finishPanelChunks addHighVec cell.tau oneSubEps highChunks with
       | some lowTotals, some highTotals =>
           checkCellTotalsForNs rhoLo rhoHi cell.c cell.tau eps target
             endN endH ns lowTotals highTotals
       | _, _ => false)

/-- Kernel-verified constant evaluation of `DInterval.profileA0Checked`. -/
theorem prawitzProfileA0Checked_eq :
    DInterval.profileA0Checked = some prawitzProfileA0Val := by
  prawitz_kernel_eq_rfl

/-- Kernel-verified constant evaluation of `endpointNUpperChecked prawitzDefaultEps`. -/
theorem prawitzDefaultEndN_eq :
    endpointNUpperChecked prawitzDefaultEps = some prawitzDefaultEndNVal := by
  prawitz_kernel_eq_rfl

/-- Kernel-verified constant evaluation of `endpointHUpperChecked prawitzDefaultEps`. -/
theorem prawitzDefaultEndH_eq :
    endpointHUpperChecked prawitzDefaultEps = some prawitzDefaultEndHVal := by
  prawitz_kernel_eq_rfl

private theorem takePanels_append_dropPanels {α : Type} :
    ∀ (n : Nat) (xs : List α), takePanels n xs ++ dropPanels n xs = xs
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ n, x :: rest => by
      simp only [takePanels, dropPanels, List.cons_append,
        takePanels_append_dropPanels n rest]

private theorem mapLeafOption_takePanels {α β : Type} (f : α → Option β) :
    ∀ (n : Nat) (xs : List α),
      mapLeafOption f (takePanels n xs) = takePanels n (mapLeafOption f xs)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ n, x :: rest => by
      simp only [takePanels, mapLeafOption, mapLeafOption_takePanels f n rest]

private theorem mapLeafOption_dropPanels {α β : Type} (f : α → Option β) :
    ∀ (n : Nat) (xs : List α),
      mapLeafOption f (dropPanels n xs) = dropPanels n (mapLeafOption f xs)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ n, _ :: rest => by
      simp only [dropPanels, mapLeafOption, mapLeafOption_dropPanels f n rest]

private theorem takePanels_pairReduceAux {α : Type} (comb : α → α → Option α) :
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
      rw [takePanels_pairReduceAux comb k rest]

private theorem dropPanels_pairReduceAux {α : Type} (comb : α → α → Option α) :
    ∀ (k : Nat) (xs : List (Option α)),
      dropPanels k (pairReduceAux comb none xs) =
        pairReduceAux comb none (dropPanels (Nat.mul 2 k) xs)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ k, [_] => by cases k <;> rfl
  | Nat.succ k, _ :: _ :: rest => by
      change dropPanels k (pairReduceAux comb none rest) =
        pairReduceAux comb none (dropPanels (Nat.mul 2 k) rest)
      rw [dropPanels_pairReduceAux comb k rest]

private theorem pairReduce4_split16 {α β : Type} (comb : β → β → Option β)
    (f : α → Option β) (xs : List α) :
    pairReduce4 comb (mapLeafOption f xs) =
      pairReduce4 comb (mapLeafOption f (takePanels 16 xs)) ++
        pairReduce4 comb (mapLeafOption f (dropPanels 16 xs)) := by
  have hsplit := (takePanels_append_dropPanels 1
    (pairReduce4 comb (mapLeafOption f xs))).symm
  have htake :
      takePanels 1 (pairReduce4 comb (mapLeafOption f xs)) =
        pairReduce4 comb (mapLeafOption f (takePanels 16 xs)) := by
    unfold pairReduce4
    rw [takePanels_pairReduceAux, takePanels_pairReduceAux,
      takePanels_pairReduceAux, takePanels_pairReduceAux]
    change pairReduce4 comb (takePanels 16 (mapLeafOption f xs)) = _
    rw [mapLeafOption_takePanels]
    rfl
  have hdrop :
      dropPanels 1 (pairReduce4 comb (mapLeafOption f xs)) =
        pairReduce4 comb (mapLeafOption f (dropPanels 16 xs)) := by
    unfold pairReduce4
    rw [dropPanels_pairReduceAux, dropPanels_pairReduceAux,
      dropPanels_pairReduceAux, dropPanels_pairReduceAux]
    change pairReduce4 comb (dropPanels 16 (mapLeafOption f xs)) = _
    rw [mapLeafOption_dropPanels]
    rfl
  rw [← htake, ← hdrop]
  exact hsplit

private theorem treeReduceAux_succ_succ {α : Type} (comb : α → α → Option α)
    (fuel : Nat) (xs : List (Option α)) :
    treeReduceAux comb (Nat.succ (Nat.succ fuel)) xs =
      treeReduceAux comb (Nat.succ fuel) (pairReduceAux comb none xs) := by
  cases xs with
  | nil => rfl
  | cons _ rest =>
    cases rest <;> rfl

private theorem treeReduceAux_twenty_eq_sixteen_pairReduce4 {α : Type}
    (comb : α → α → Option α) (xs : List (Option α)) :
    treeReduceAux comb 20 xs = treeReduceAux comb 16 (pairReduce4 comb xs) := by
  rw [treeReduceAux_succ_succ, treeReduceAux_succ_succ,
    treeReduceAux_succ_succ, treeReduceAux_succ_succ]
  rfl

/-- One-step 16-panel unrolling identity for `lowPanels`. -/
theorem evalLowChunks_step (ns : List Nat) (rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (j : Nat) (panels : List PrawitzLowPanelSpec) :
    pairReduce4 (combPanelSeg addLowVec)
        (mapLeafOption (lowPanelLeaf ns rhoHi hHi c jsqI a0I) (iterDrop16 j panels)) =
      evalLowChunk16 ns rhoHi hHi c jsqI a0I j panels ++
        pairReduce4 (combPanelSeg addLowVec)
          (mapLeafOption (lowPanelLeaf ns rhoHi hHi c jsqI a0I)
            (iterDrop16 (Nat.succ j) panels)) :=
  pairReduce4_split16 _ _ (iterDrop16 j panels)

/-- One-step 16-panel unrolling identity for `highPanels`. -/
theorem evalHighChunks_step (ns : List Nat) (rhoHi hHi c : URat) (jsqI a0I : DInterval)
    (j : Nat) (panels : List PrawitzHighPanelSpec) :
    pairReduce4 (combPanelSeg addHighVec)
        (mapLeafOption (highPanelLeaf ns rhoHi hHi c jsqI a0I) (iterDrop16 j panels)) =
      evalHighChunk16 ns rhoHi hHi c jsqI a0I j panels ++
        pairReduce4 (combPanelSeg addHighVec)
          (mapLeafOption (highPanelLeaf ns rhoHi hHi c jsqI a0I)
            (iterDrop16 (Nat.succ j) panels)) :=
  pairReduce4_split16 _ _ (iterDrop16 j panels)

/-- Terminal empty-tail identity after all `16`-panel slices of `panels` are consumed. -/
theorem pairReduce4_iterDrop16_nil {α β : Type} (comb : β → β → Option β)
    (f : α → Option β) {k : Nat} {panels : List α} (hnil : iterDrop16 k panels = []) :
    pairReduce4 comb (mapLeafOption f (iterDrop16 k panels)) = [] := by
  rw [hnil]
  rfl

private theorem reduceContiguousSegments_eq_finishPanelChunks {α β : Type}
    (evalLeaf : α → Option (PanelSeg β)) (comb : β → β → Option β)
    (start finish : URat) (xs : List α)
    {chunks : List (Option (PanelSeg β))}
    (hchunks : pairReduce4 (combPanelSeg comb) (mapLeafOption evalLeaf xs) = chunks) :
    reduceContiguousSegments evalLeaf comb start finish xs =
      finishPanelChunks comb start finish chunks := by
  unfold reduceContiguousSegments finishPanelChunks
  rw [treeReduceAux_twenty_eq_sixteen_pairReduce4, hchunks]

/-- Modular cell assembly theorem reducing `checkHCellSpec` to pre-evaluated
16-panel segment chunks (`lowChunks`, `highChunks`) and shallow segment-tree finish
(`checkHCellHeaderAndFinish`), bounding per-theorem kernel WHNF cache memory. -/
theorem checkHCellSpec_of_chunks
    {ns : List Nat} {rhoLo rhoHi betaHiLo eps target : URat}
    {cell : PrawitzHCellSpec} {jsqI a0I : DInterval} {endN endH : SInt}
    {lowChunks : List (Option (PanelSeg (List (SInt × SInt))))}
    {highChunks : List (Option (PanelSeg (List SInt)))}
    (hjsq : cellJsquareDI rhoHi cell.zetaLo = some jsqI)
    (ha0 : DInterval.profileA0Checked = some a0I)
    (hendN : endpointNUpperChecked eps = some endN)
    (hendH : endpointHUpperChecked eps = some endH)
    (hlow :
      pairReduce4 (combPanelSeg addLowVec)
        (mapLeafOption (lowPanelLeaf ns rhoHi cell.hHi cell.c jsqI a0I) cell.lowPanels) =
        lowChunks)
    (hhigh :
      pairReduce4 (combPanelSeg addHighVec)
        (mapLeafOption (highPanelLeaf ns rhoHi cell.hHi cell.c jsqI a0I) cell.highPanels) =
        highChunks)
    (hfin :
      checkHCellHeaderAndFinish ns rhoLo rhoHi betaHiLo eps target cell
        endN endH lowChunks highChunks = true) :
    checkHCellSpec ns rhoLo rhoHi betaHiLo eps target cell = true := by
  unfold checkHCellHeaderAndFinish at hfin
  unfold checkHCellSpec
  rw [Bool.and_eq_true] at hfin ⊢
  refine ⟨hfin.1, ?_⟩
  rcases (Bool.and_eq_true _ _).mp hfin.2 with ⟨htau_ose, hbody⟩
  rw [Bool.and_eq_true]
  refine ⟨htau_ose, ?_⟩
  rw [hjsq, ha0, hendN, hendH]
  dsimp only
  unfold checkLowPanelsWithA0 checkHighPanelsWithA0
  have hlow_fn :
      (fun p =>
        match evalLowPanelWithA0Checked ns rhoHi cell.hHi cell.c jsqI a0I p with
        | none => none
        | some v => some { lo := p.tL, hi := p.tR, val := v }) =
        lowPanelLeaf ns rhoHi cell.hHi cell.c jsqI a0I := rfl
  have hhigh_fn :
      (fun p =>
        match evalHighPanelWithA0Checked ns rhoHi cell.hHi cell.c jsqI a0I p with
        | none => none
        | some v => some { lo := p.tL, hi := p.tR, val := v }) =
        highPanelLeaf ns rhoHi cell.hHi cell.c jsqI a0I := rfl
  rw [hlow_fn, hhigh_fn,
    reduceContiguousSegments_eq_finishPanelChunks _ _ _ _ _ hlow,
    reduceContiguousSegments_eq_finishPanelChunks _ _ _ _ _ hhigh]
  exact hbody

/-! ## 2. Real Soundness Proofs and Unconditional Score Bounds -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real

/-- Concrete `(a, b)`-independent real majorant enclosed by `evalModulusJetWithA0Checked`
(ensuring full-panel and midpoint 2-jets enclose the identical `C^2` real function). -/
def modulusModeMajorant (rhoHi hHi zetaLo c : URat) (mode : ModulusMode) (t : ℝ) : ℝ :=
  let u := c.toReal * t
  let D := rhoHi.toReal + hHi.toReal
  match mode with
  | .one => 1
  | .line => Real.sqrt (1 - u ^ 2 + 2 * fourierProfileKappa * D * u ^ 3)
  | .curve => Real.sqrt (1 - (2 * fourierProfileA0 / D ^ 2) * (1 - Real.cos (D * u)))
  | .coord reSq =>
      let r := rhoHi.toReal
      let co := Real.cos u
      let re := co + (r - 1) * u ^ 3 / 6
      Real.sqrt (sqChoiceReal reSq co re + prawitzCellJsquare r zetaLo.toReal * u ^ 6)

/-! ### 2.1 Structural List, Segment-Tree, and Arithmetic Helpers -/

private theorem option_ite_some {α : Type} {c : Bool} {x : α} {y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with
  | false => simp at h
  | true => simp at h; exact ⟨rfl, h⟩

private theorem option_ite_bind_some {α : Type} {c : Bool} {m : Option α} {y : α}
    (h : (if c then m else none) = some y) : c = true ∧ m = some y := by
  cases c with
  | false => simp at h
  | true => simp at h; exact ⟨rfl, h⟩

private theorem sint_letForce_eq {α : Type} (s : SInt) (k : SInt → α) :
    s.letForce k = k s :=
  SInt.letForce_eq s k

private theorem allBoolList_iff {α : Type} (p : α → Bool) (xs : List α) :
    allBoolList p xs = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [allBoolList]
  | cons a rest ih =>
    simp only [allBoolList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

/-- Modular strip assembly theorem: reduces `checkRhoStripSpec` to `checkRhoStripHeader`
plus individual per-cell `checkHCellSpec` obligations. -/
theorem checkRhoStripSpec_of_cells
    {ns : List Nat} {eps target : URat} {strip : PrawitzRhoStripSpec}
    (hhead : checkRhoStripHeader ns eps target strip = true)
    (hcells : ∀ cell ∈ strip.cells,
      checkHCellSpec ns strip.rhoLo strip.rhoHi strip.betaHiLo eps target cell = true) :
    checkRhoStripSpec ns eps target strip = true := by
  unfold checkRhoStripSpec
  rw [Bool.and_eq_true, allBoolList_iff]
  exact ⟨hhead, hcells⟩

/-- Modular cover assembly theorem: reduces `checkCoverSpec` to `checkCoverHeader`
plus individual per-strip `checkRhoStripSpec` obligations. -/
theorem checkCoverSpec_of_strips
    {cover : PrawitzCoverSpec}
    (hhead : checkCoverHeader cover = true)
    (hstrips : ∀ strip ∈ cover.strips,
      checkRhoStripSpec cover.ns cover.eps cover.target strip = true) :
    checkCoverSpec cover = true := by
  unfold checkCoverSpec
  rw [Bool.and_eq_true, allBoolList_iff]
  exact ⟨hhead, hstrips⟩

private theorem pairReduceAux_preserves {α : Type} {Inv : α → Prop}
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
      subst hoz
      exact hpend _ rfl v hv
  | cons oy rest ih =>
    cases pending with
    | none =>
      simp only [pairReduceAux]
      refine ih (some oy) ?_ (fun oz hoz => hxs oz (List.mem_cons_of_mem oy hoz))
      intro ox hox v hv
      injection hox with hox_eq
      subst hox_eq
      exact hxs oy (List.mem_cons_self) v hv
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
              (hxs (some vy) (h2 ▸ List.mem_cons_self) vy rfl)
              hv
      · refine ih none (fun _ h => nomatch h)
          (fun ow how => hxs ow (List.mem_cons_of_mem oy how)) oz hmem v hv

private theorem treeReduceAux_sound {α : Type} {Inv : α → Prop}
    (comb : α → α → Option α)
    (hcomb : ∀ a b c, Inv a → Inv b → comb a b = some c → Inv c)
    (fuel : Nat) (xs : List (Option α))
    (hxs : ∀ ox ∈ xs, ∀ v, ox = some v → Inv v)
    {out : α} (hout : treeReduceAux comb fuel xs = some out) :
    Inv out := by
  induction fuel generalizing xs with
  | zero => simp [treeReduceAux] at hout
  | succ fuel' ih =>
    unfold treeReduceAux at hout
    cases xs with
    | nil => simp at hout
    | cons ox rest =>
      cases rest with
      | nil =>
        exact hxs ox List.mem_cons_self out hout
      | cons oy rest2 =>
        exact ih (pairReduceAux comb none (ox :: oy :: rest2))
          (pairReduceAux_preserves comb hcomb none (ox :: oy :: rest2)
            (fun _ h => nomatch h) hxs)
          hout

private theorem reduceContiguousSegments_sound {α β : Type}
    {Inv : URat → URat → β → Prop}
    (evalLeaf : α → Option (PanelSeg β))
    (comb : β → β → Option β)
    (start finish : URat) (xs : List α)
    (hleaf : ∀ x ∈ xs, ∀ seg, evalLeaf x = some seg →
      seg.lo.pos = true ∧ seg.hi.valid = true ∧
        seg.lo.toReal ≤ seg.hi.toReal ∧ seg.hi.toReal ≤ 1 ∧
        Inv seg.lo seg.hi seg.val)
    (hmerge : ∀ lo1 hi1 v1 lo2 hi2 v2 v,
      lo1.pos = true → hi1.valid = true → lo2.pos = true → hi2.valid = true →
      lo1.toReal ≤ hi1.toReal → hi1.toReal = lo2.toReal →
      lo2.toReal ≤ hi2.toReal → hi2.toReal ≤ 1 →
      Inv lo1 hi1 v1 → Inv lo2 hi2 v2 → comb v1 v2 = some v →
      Inv lo1 hi2 v)
    {out : β} (h : reduceContiguousSegments evalLeaf comb start finish xs = some out) :
    ∃ lo hi : URat,
      lo.pos = true ∧ hi.valid = true ∧
      lo.toReal = start.toReal ∧ hi.toReal = finish.toReal ∧
      lo.toReal ≤ hi.toReal ∧ hi.toReal ≤ 1 ∧
      Inv lo hi out := by
  unfold reduceContiguousSegments at h
  obtain ⟨hsf, h1⟩ := option_ite_bind_some h
  clear h
  rw [Bool.and_eq_true] at hsf
  cases htr : treeReduceAux (combPanelSeg comb) 20 (mapLeafOption evalLeaf xs) with
  | none => rw [htr] at h1; cases h1
  | some seg =>
    rw [htr] at h1
    dsimp only at h1
    obtain ⟨heq, rfl⟩ := option_ite_some h1
    rw [Bool.and_eq_true] at heq
    let SegInv : PanelSeg β → Prop := fun s =>
      s.lo.pos = true ∧ s.hi.valid = true ∧
        s.lo.toReal ≤ s.hi.toReal ∧ s.hi.toReal ≤ 1 ∧ Inv s.lo s.hi s.val
    have hmap : ∀ ox ∈ mapLeafOption evalLeaf xs, ∀ s, ox = some s → SegInv s := by
      clear htr heq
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
      obtain ⟨hseam, hc⟩ := option_ite_bind_some hc
      cases hcv : comb s1.val s2.val with
      | none => rw [hcv] at hc; simp at hc
      | some v =>
        rw [hcv] at hc
        injection hc with hs3
        subst hs3
        have hseam_r : s1.hi.toReal = s2.lo.toReal :=
          URat.toReal_eq_of_eqVal hs1.2.1 (s2.lo.valid_of_pos hs2.1) hseam
        exact ⟨hs1.1, hs2.2.1,
          hs1.2.2.1.trans (hseam_r.le.trans hs2.2.2.1),
          hs2.2.2.2.1,
          hmerge s1.lo s1.hi s1.val s2.lo s2.hi s2.val v
            hs1.1 hs1.2.1 hs2.1 hs2.2.1 hs1.2.2.1 hseam_r hs2.2.2.1 hs2.2.2.2.1
            hs1.2.2.2.2 hs2.2.2.2.2 hcv⟩
    obtain ⟨hlo_pos, hhi_val, hle, hhi_le1, hinv⟩ :=
      treeReduceAux_sound (combPanelSeg comb) hcombSeg 20
        (mapLeafOption evalLeaf xs) hmap htr
    have hlo_eq : seg.lo.toReal = start.toReal :=
      URat.toReal_eq_of_eqVal (seg.lo.valid_of_pos hlo_pos) hsf.1 heq.1
    have hhi_eq : seg.hi.toReal = finish.toReal :=
      URat.toReal_eq_of_eqVal hhi_val hsf.2 heq.2
    exact ⟨seg.lo, seg.hi, hlo_pos, hhi_val, hlo_eq, hhi_eq, hle, hhi_le1, hinv⟩

/-! ### 2.2 `midpointAndWidth`, `cellJsquareDI`, and `quadPanelUpper` Soundness -/

private theorem midpointAndWidth_props {a b : URat}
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
    have ha_bd : a.num * b.den < b.num * a.den := by omega
    have hbn_ad : b.num * a.den < b.den * a.den :=
      Nat.mul_lt_mul_of_pos_right hb_num_lt (by omega : 0 < a.den)
    have hcomm : b.den * a.den = a.den * b.den := Nat.mul_comm _ _
    omega
  have hmid_eq : mid.toReal = (a.toReal + b.toReal) / 2 := by
    dsimp [mid, midpointAndWidth, URat.toReal]
    push_cast
    field_simp [had_pos.ne', hbd_pos.ne']
  have hmid_mem : mid.toReal ∈ Set.Icc a.toReal b.toReal := by
    rw [hmid_eq]
    exact ⟨by linarith, by linarith⟩
  have hwidth_val : width.valid = true := by
    dsimp [width, midpointAndWidth, URat.valid]
    rw [Nat.ble_eq]
    exact Nat.mul_le_mul ha_pos.2 hb_val
  have hwidth_eq : width.toReal = b.toReal - a.toReal := by
    dsimp [width, midpointAndWidth, URat.toReal]
    have hle_sub : a.num * b.den ≤ b.num * a.den := by omega
    rw [Nat.cast_sub hle_sub]
    push_cast
    field_simp [had_pos.ne', hbd_pos.ne']
  exact ⟨hmid_pos, hmid_val, hmid_lt1, hmid_eq, hmid_mem,
    hwidth_val, hwidth_eq, ha_r_pos, hab_r, hb_r_lt1⟩

private theorem mem_maxZero_min {c1 c2 : DInterval} {x y : ℝ}
    (hc1 : c1.mem x) (hc2 : c2.mem y) (hm_nn : 0 ≤ min x y) :
    (⟨SInt.maxZero (SInt.min c1.lo c2.lo),
      SInt.maxZero (SInt.min c1.hi c2.hi)⟩ : DInterval).mem (min x y) := by
  dsimp [DInterval.mem]
  rw [SInt.toReal_maxZero, SInt.toReal_min, SInt.toReal_maxZero, SInt.toReal_min]
  refine ⟨max_le hm_nn (min_le_min hc1.1 hc2.1), ?_⟩
  exact (min_le_min hc1.2 hc2.2).trans (le_max_right 0 _)

/-- Soundness of `cellJsquareDI`: produces a certified `DInterval` enclosing
`prawitzCellJsquare rhoHi.toReal zetaLo.toReal`. -/
theorem mem_cellJsquareDI {rhoHi zetaLo : URat} {jsqI : DInterval}
    (h : cellJsquareDI rhoHi zetaLo = some jsqI) :
    jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal) ∧
      1 ≤ rhoHi.toReal ∧ zetaLo.toReal ≤ rhoHi.toReal := by
  unfold cellJsquareDI at h
  dsimp only [DInterval.letForce] at h
  obtain ⟨hg, rfl⟩ := option_ite_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨hr_val, hz_val⟩, hr_ge1⟩, hz_le_r⟩
  have hr1 : 1 ≤ rhoHi.toReal := by
    have h1 := URat.toReal_le_of_leVal (by decide) hr_val hr_ge1
    simpa [URat.toReal] using h1
  have hzr : zetaLo.toReal ≤ rhoHi.toReal :=
    URat.toReal_le_of_leVal hz_val hr_val hz_le_r
  have hrSub1_val : (⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩ : URat).valid = true := hr_val
  have hr_den_le : rhoHi.den ≤ rhoHi.num := by
    unfold URat.leVal at hr_ge1
    rw [Nat.ble_eq] at hr_ge1
    change 1 * rhoHi.den ≤ rhoHi.num * 1 at hr_ge1
    omega
  have hrSub1_eq : (⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩ : URat).toReal =
      rhoHi.toReal - 1 := by
    unfold URat.toReal
    have hr_den_pos : (0 : ℝ) < (rhoHi.den : ℝ) := by
      unfold URat.valid at hr_val; rw [Nat.ble_eq] at hr_val
      exact_mod_cast (by omega : 0 < rhoHi.den)
    change ((rhoHi.num - rhoHi.den : Nat) : ℝ) / (rhoHi.den : ℝ) = _
    rw [Nat.cast_sub hr_den_le]
    field_simp [hr_den_pos.ne']
  have hrI := DInterval.mem_ofURat hr_val
  have hzI := DInterval.mem_ofURat hz_val
  have hrSub1I : (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩).mem
      (rhoHi.toReal - 1) := hrSub1_eq ▸ DInterval.mem_ofURat hrSub1_val
  have h53 : (DInterval.ofURat ⟨5, 3⟩).mem (5 / 3 : ℝ) := by
    have hm := DInterval.mem_ofURat (q := ⟨5, 3⟩) (by decide)
    simpa [URat.toReal] using hm
  have hc1 := DInterval.mem_mul hrSub1I (DInterval.mem_add hrI h53)
  have hc2 := DInterval.mem_sub (DInterval.mem_sq hrI) (DInterval.mem_sq hzI)
  let mReal := min ((rhoHi.toReal - 1) * (rhoHi.toReal + 5 / 3))
    (rhoHi.toReal ^ 2 - zetaLo.toReal ^ 2)
  have hm_nn : 0 ≤ mReal := by
    refine le_min (mul_nonneg (by linarith) (by linarith)) ?_
    have hsq : zetaLo.toReal ^ 2 ≤ rhoHi.toReal ^ 2 :=
      pow_le_pow_left₀ zetaLo.toReal_nonneg hzr 2
    linarith
  have hmin_mem := mem_maxZero_min hc1 hc2 hm_nn
  have hdiv := DInterval.mem_divNat hmin_mem (by decide : 1 ≤ 36)
  have heq : mReal / ((36 : Nat) : ℝ) = prawitzCellJsquare rhoHi.toReal zetaLo.toReal := by
    dsimp [mReal]
    unfold prawitzCellJsquare
    norm_num
  rw [heq] at hdiv
  exact ⟨hdiv, hr1, hzr⟩

/-- Soundness of `quadPanelUpper`: combines the whole-panel Darboux bound
`(b - a) * sup F` and the midpoint + curvature quadrature bound
`(b - a) * (F ((a + b) / 2) + (b - a)^2 * max 0 M₂ / 24)` for any `C^2`-enclosed
majorant `F` dominating `f` on `[a, b]`. -/
theorem le_of_quadPanelUpper {fullJet midJet : Jet2} {width : URat}
    {F f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw_val : width.valid = true) (hw_eq : width.toReal = b - a)
    (hFull : fullJet.EnclosesOn F a b)
    (hMid : midJet.v.mem (F ((a + b) / 2)))
    (hf_int : IntegrableOn f (Set.Ioc a b))
    (hf_le : ∀ t ∈ Set.Icc a b, f t ≤ F t) :
    (∫ t in Set.Ioc a b, f t) ≤ (quadPanelUpper fullJet midJet width).toReal := by
  have hmono : (∫ t in Set.Ioc a b, f t) ≤ ∫ t in Set.Ioc a b, F t :=
    setIntegral_mono_on hf_int hFull.integrableOn_Ioc measurableSet_Ioc
      fun t ht => hf_le t (Set.Ioc_subset_Icc_self ht)
  have hsup : (∫ t in Set.Ioc a b, F t) ≤ (b - a) * fullJet.v.hi.toReal :=
    setIntegral_Ioc_le_width_mul_sup hab hFull.integrableOn_Ioc
      fun t ht => (hFull.mem_v ht).2
  rcases hFull with ⟨F₁, F₂, hF, hF₁, hFmem⟩
  have hquad :
      (∫ t in Set.Ioc a b, F t) ≤
        (b - a) * (F ((a + b) / 2) + (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / 24) :=
    setIntegral_Ioc_le_midpoint_add_second_deriv_max hab hF hF₁
      fun t ht => (hFmem t ht).2.2.2
  have hw_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hwI : (DInterval.ofURat width).mem (b - a) :=
    hw_eq ▸ DInterval.mem_ofURat hw_val
  have hddMax : (⟨SInt.zero, SInt.maxZero fullJet.dd.hi⟩ : DInterval).mem
      (max 0 fullJet.dd.hi.toReal) := by
    dsimp [DInterval.mem]
    rw [SInt.toReal_zero, SInt.toReal_maxZero]
    exact ⟨le_max_left 0 _, le_rfl⟩
  have hcurv := DInterval.mem_divNat
    (DInterval.mem_mul (DInterval.mem_sq hwI) hddMax) (by decide : 1 ≤ 24)
  let curv := DInterval.divNat
    (DInterval.mul (DInterval.sq (DInterval.ofURat width))
      ⟨SInt.zero, SInt.maxZero fullJet.dd.hi⟩) 24
  let midPlusCurv := SInt.add midJet.v.hi curv.hi
  have hmpc_le :
      F ((a + b) / 2) + (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / 24 ≤
        midPlusCurv.toReal := by
    dsimp [midPlusCurv]
    rw [SInt.toReal_add]
    have hc_eq : (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / (24 : Nat) =
        (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / 24 := by norm_num
    have hcurv_hi : (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / 24 ≤ curv.hi.toReal :=
      hc_eq ▸ hcurv.2
    exact add_le_add hMid.2 hcurv_hi
  have hquad2 : (∫ t in Set.Ioc a b, F t) ≤ (b - a) * midPlusCurv.toReal :=
    hquad.trans (mul_le_mul_of_nonneg_left hmpc_le hw_nn)
  let bestFactor := SInt.min fullJet.v.hi midPlusCurv
  have hbf : (∫ t in Set.Ioc a b, f t) ≤ (b - a) * bestFactor.toReal := by
    dsimp [bestFactor]
    rw [SInt.toReal_min]
    rcases le_total fullJet.v.hi.toReal midPlusCurv.toReal with hle | hle
    · rw [min_eq_left hle]; exact hmono.trans hsup
    · rw [min_eq_right hle]; exact hmono.trans hquad2
  have hbf_max : (b - a) * bestFactor.toReal ≤ (b - a) * max 0 bestFactor.toReal :=
    mul_le_mul_of_nonneg_left (le_max_right 0 _) hw_nn
  have hfacI : (⟨SInt.zero, SInt.maxZero bestFactor⟩ : DInterval).mem
      (max 0 bestFactor.toReal) := by
    dsimp [DInterval.mem]
    rw [SInt.toReal_zero, SInt.toReal_maxZero]
    exact ⟨le_max_left 0 _, le_rfl⟩
  have hprod := DInterval.mem_mul hwI hfacI
  exact (hbf.trans hbf_max).trans hprod.2

/-- Soundness of `darbouxSupUpper` (`width * max(0, supHi)`). -/
theorem le_of_darbouxSupUpper {supHi : SInt} {width : URat} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw_val : width.valid = true) (hw_eq : width.toReal = b - a)
    (hf_int : IntegrableOn f (Set.Ioc a b))
    (hf_le : ∀ t ∈ Set.Icc a b, f t ≤ supHi.toReal) :
    (∫ t in Set.Ioc a b, f t) ≤ (darbouxSupUpper supHi width).toReal := by
  have hsup := setIntegral_Ioc_le_width_mul_sup hab hf_int hf_le
  have hw_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hmax : (b - a) * supHi.toReal ≤ (b - a) * max 0 supHi.toReal :=
    mul_le_mul_of_nonneg_left (le_max_right 0 _) hw_nn
  have hwI : (DInterval.ofURat width).mem (b - a) :=
    hw_eq ▸ DInterval.mem_ofURat hw_val
  have hfacI : (⟨SInt.zero, SInt.maxZero supHi⟩ : DInterval).mem (max 0 supHi.toReal) := by
    dsimp [DInterval.mem]
    rw [SInt.toReal_zero, SInt.toReal_maxZero]
    exact ⟨le_max_left 0 _, le_rfl⟩
  exact (hsup.trans hmax).trans (DInterval.mem_mul hwI hfacI).2

/-! ### 2.3 `SqChoiceMode`, `quadMulUpper`, Modulus, and Panel Soundness -/

private theorem sint_false_maxZero_mag (s : SInt) :
    (⟨false, (SInt.maxZero s).mag⟩ : SInt) = SInt.maxZero s := by
  cases s with
  | mk neg mag => cases neg <;> rfl

private theorem width_mags_le {width : URat} {a b : ℝ}
    (hab : a ≤ b) (hw_val : width.valid = true) (hw_eq : width.toReal = b - a) :
    let wHiMag := (SInt.maxZero (DInterval.ofURat width).hi).mag
    let wSqDiv24HiMag := natDivCeil (scaleCeil (Nat.mul wHiMag wHiMag)) 24
    b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal ∧
      (b - a) ^ 2 / 24 ≤ (⟨false, wSqDiv24HiMag⟩ : SInt).toReal := by
  have hw_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hwI : (DInterval.ofURat width).mem (b - a) :=
    hw_eq ▸ DInterval.mem_ofURat hw_val
  let wHiMag := (SInt.maxZero (DInterval.ofURat width).hi).mag
  have hw_le : b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal := by
    rw [sint_false_maxZero_mag, SInt.toReal_maxZero]
    exact hwI.2.trans (le_max_right 0 _)
  have hwI_pos : (⟨SInt.zero, ⟨false, wHiMag⟩⟩ : DInterval).mem (b - a) := by
    dsimp [DInterval.mem]
    rw [SInt.toReal_zero]
    exact ⟨hw_nn, hw_le⟩
  have hwSq := DInterval.mem_sq hwI_pos
  have hwSqI_pos :
      (⟨SInt.zero, ⟨false, scaleCeil (Nat.mul wHiMag wHiMag)⟩⟩ : DInterval).mem ((b - a) ^ 2) := by
    dsimp [DInterval.mem]
    rw [SInt.toReal_zero]
    exact ⟨sq_nonneg _, hwSq.2⟩
  have hw24 := DInterval.mem_divNat hwSqI_pos (by decide : 1 ≤ 24)
  have h24_eq : (b - a) ^ 2 / (24 : Nat) = (b - a) ^ 2 / 24 := by norm_num
  rw [h24_eq] at hw24
  exact ⟨hw_le, hw24.2⟩

/-- Soundness of `quadMulUpper`: combines whole-panel Darboux `width * sup` and
midpoint + second-derivative curvature quadrature for any product `fA * fB` of
`C^2`-enclosed majorants dominating `f` on `[a, b]`. -/
theorem le_of_quadMulUpper {A B : Jet2} {midVal : DInterval}
    {wHiMag wSqDiv24HiMag : Nat} {fA fB f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hw : b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal)
    (hw24 : (b - a) ^ 2 / 24 ≤ (⟨false, wSqDiv24HiMag⟩ : SInt).toReal)
    (hA : A.EnclosesOn fA a b) (hB : B.EnclosesOn fB a b)
    (hMid : midVal.mem (fA ((a + b) / 2) * fB ((a + b) / 2)))
    (hf_int : IntegrableOn f (Set.Ioc a b))
    (hf_le : ∀ t ∈ Set.Icc a b, f t ≤ fA t * fB t) :
    (∫ t in Set.Ioc a b, f t) ≤
      (quadMulUpper A B midVal wHiMag wSqDiv24HiMag).toReal := by
  let fullJet := Jet2.mul A B
  have hFull : fullJet.EnclosesOn (fun t => fA t * fB t) a b := Jet2.enclosesOn_mul hA hB
  have hmono : (∫ t in Set.Ioc a b, f t) ≤ ∫ t in Set.Ioc a b, fA t * fB t :=
    setIntegral_mono_on hf_int hFull.integrableOn_Ioc measurableSet_Ioc
      fun t ht => hf_le t (Set.Ioc_subset_Icc_self ht)
  have hvHi_eq : DInterval.mulHi A.v B.v = fullJet.v.hi := DInterval.mulHi_eq_mul_hi A.v B.v
  have hddHi_eq :
      SInt.add
        (SInt.add (DInterval.mulHi A.dd B.v)
          ⟨(DInterval.mulHi A.d B.d).neg, Nat.mul 2 (DInterval.mulHi A.d B.d).mag⟩)
        (DInterval.mulHi A.v B.dd) = fullJet.dd.hi := by
    dsimp [fullJet, Jet2.mul, DInterval.add, DInterval.mulNat]
    rw [DInterval.mulHi_eq_mul_hi A.dd B.v, DInterval.mulHi_eq_mul_hi A.d B.d,
      DInterval.mulHi_eq_mul_hi A.v B.dd]
  have hsup : (∫ t in Set.Ioc a b, fA t * fB t) ≤ (b - a) * (DInterval.mulHi A.v B.v).toReal := by
    rw [hvHi_eq]
    exact setIntegral_Ioc_le_width_mul_sup hab hFull.integrableOn_Ioc
      fun t ht => (hFull.mem_v ht).2
  rcases hFull with ⟨F₁, F₂, hF, hF₁, hFmem⟩
  have hquad :
      (∫ t in Set.Ioc a b, fA t * fB t) ≤
        (b - a) * (fA ((a + b) / 2) * fB ((a + b) / 2) +
          (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / 24) :=
    setIntegral_Ioc_le_midpoint_add_second_deriv_max hab hF hF₁
      fun t ht => (hFmem t ht).2.2.2
  have hw_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hw24_nn : 0 ≤ (b - a) ^ 2 / 24 := by positivity
  let ddPosMag := (SInt.maxZero fullJet.dd.hi).mag
  have hddPos : (⟨SInt.zero, ⟨false, ddPosMag⟩⟩ : DInterval).mem
      (max 0 fullJet.dd.hi.toReal) := by
    dsimp [DInterval.mem, ddPosMag]
    rw [SInt.toReal_zero, sint_false_maxZero_mag, SInt.toReal_maxZero]
    exact ⟨le_max_left 0 _, le_rfl⟩
  have hw24I : (⟨SInt.zero, ⟨false, wSqDiv24HiMag⟩⟩ : DInterval).mem ((b - a) ^ 2 / 24) := by
    dsimp [DInterval.mem]; rw [SInt.toReal_zero]; exact ⟨hw24_nn, hw24⟩
  have hcurv := DInterval.mem_mul hw24I hddPos
  have hcurv_le :
      (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / 24 ≤
        (⟨false, scaleCeil (Nat.mul wSqDiv24HiMag ddPosMag)⟩ : SInt).toReal := by
    have heq : (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / 24 =
        ((b - a) ^ 2 / 24) * max 0 fullJet.dd.hi.toReal := by ring
    rw [heq]
    exact hcurv.2
  let midPlusCurv :=
    SInt.add midVal.hi ⟨false, scaleCeil (Nat.mul wSqDiv24HiMag ddPosMag)⟩
  have hmpc_le :
      fA ((a + b) / 2) * fB ((a + b) / 2) +
        (b - a) ^ 2 * max 0 fullJet.dd.hi.toReal / 24 ≤ midPlusCurv.toReal := by
    dsimp [midPlusCurv]
    rw [SInt.toReal_add]
    exact add_le_add hMid.2 hcurv_le
  have hquad2 : (∫ t in Set.Ioc a b, fA t * fB t) ≤ (b - a) * midPlusCurv.toReal :=
    hquad.trans (mul_le_mul_of_nonneg_left hmpc_le hw_nn)
  let best := SInt.min (DInterval.mulHi A.v B.v) midPlusCurv
  have hbf : (∫ t in Set.Ioc a b, f t) ≤ (b - a) * best.toReal := by
    dsimp [best]
    rw [SInt.toReal_min]
    rcases le_total (DInterval.mulHi A.v B.v).toReal midPlusCurv.toReal with hle | hle
    · rw [min_eq_left hle]; exact hmono.trans hsup
    · rw [min_eq_right hle]; exact hmono.trans hquad2
  have hbf_max : (b - a) * best.toReal ≤ (b - a) * max 0 best.toReal :=
    mul_le_mul_of_nonneg_left (le_max_right 0 _) hw_nn
  let bestMag := (SInt.maxZero best).mag
  have hbestI : (⟨SInt.zero, ⟨false, bestMag⟩⟩ : DInterval).mem (max 0 best.toReal) := by
    dsimp [DInterval.mem, bestMag]
    rw [SInt.toReal_zero, sint_false_maxZero_mag, SInt.toReal_maxZero]
    exact ⟨le_max_left 0 _, le_rfl⟩
  have hwI_pos : (⟨SInt.zero, ⟨false, wHiMag⟩⟩ : DInterval).mem (b - a) := by
    dsimp [DInterval.mem]; rw [SInt.toReal_zero]; exact ⟨hw_nn, hw⟩
  have hprod := DInterval.mem_mul hwI_pos hbestI
  have hqm_eq : quadMulUpper A B midVal wHiMag wSqDiv24HiMag =
      ⟨false, scaleCeil (Nat.mul wHiMag bestMag)⟩ := by
    unfold quadMulUpper
    dsimp only
    rw [hddHi_eq]
  rw [hqm_eq]
  exact (hbf.trans hbf_max).trans hprod.2

private theorem mem_evalSqChoiceDI {aI bI : DInterval} {x y : ℝ}
    {choice : SqChoiceMode} (hval : choice.valid = true)
    (ha : aI.mem x) (hb : bI.mem y) :
    (evalSqChoiceDI aI bI choice).mem (sqChoiceReal choice x y) := by
  cases choice with
  | left => exact DInterval.mem_sq ha
  | right => exact DInterval.mem_sq hb
  | const cap =>
    unfold SqChoiceMode.valid at hval
    exact DInterval.mem_ofURat hval

private theorem evalSqChoiceChecked_sound {aJ bJ outJ : Jet2} {signI : DInterval}
    {choice : SqChoiceMode} {fA fB : ℝ → ℝ} {L R : ℝ}
    (h : evalSqChoiceChecked aJ bJ signI choice = some outJ)
    (ha : aJ.EnclosesOn fA L R) (hb : bJ.EnclosesOn fB L R) :
    choice.valid = true ∧
      outJ = evalSqChoiceUnchecked aJ bJ choice ∧
      outJ.EnclosesOn (fun t => sqChoiceReal choice (fA t) (fB t)) L R ∧
      (∀ t ∈ Set.Icc L R, signI.mem (fA t + fB t) →
        ∀ x ∈ Set.Icc (fA t) (fB t), x ^ 2 ≤ sqChoiceReal choice (fA t) (fB t)) := by
  cases choice with
  | left =>
    unfold evalSqChoiceChecked at h
    obtain ⟨hble, rfl⟩ := option_ite_some h
    have hhi0 : signI.hi.toReal ≤ 0 := by
      have hb' := (SInt.ble_iff_toReal_le signI.hi SInt.zero).mp hble
      rwa [SInt.toReal_zero] at hb'
    refine ⟨rfl, rfl, Jet2.enclosesOn_sq ha, fun t _ hsum x hx => ?_⟩
    exact sq_le_of_mem_Icc_of_sum_nonpos hx (hsum.2.trans hhi0)
  | right =>
    unfold evalSqChoiceChecked at h
    obtain ⟨hble, rfl⟩ := option_ite_some h
    have hlo0 : 0 ≤ signI.lo.toReal := by
      have hb' := (SInt.ble_iff_toReal_le SInt.zero signI.lo).mp hble
      rwa [SInt.toReal_zero] at hb'
    refine ⟨rfl, rfl, Jet2.enclosesOn_sq hb, fun t _ hsum x hx => ?_⟩
    exact sq_le_of_mem_Icc_of_sum_nonneg hx (hlo0.trans hsum.1)
  | const cap =>
    unfold evalSqChoiceChecked at h
    obtain ⟨hcap_val, h⟩ := option_ite_bind_some h
    dsimp only at h
    obtain ⟨hble, rfl⟩ := option_ite_some h
    rw [Bool.and_eq_true] at hble
    have hcapI := DInterval.mem_ofURat hcap_val
    refine ⟨hcap_val, rfl, Jet2.enclosesOn_const hcapI L R, fun t ht _ x hx => ?_⟩
    have ha_sq := DInterval.mem_sq (ha.mem_v ht)
    have hb_sq := DInterval.mem_sq (hb.mem_v ht)
    have ha_cap : fA t ^ 2 ≤ cap.toReal :=
      ha_sq.2.trans (((SInt.ble_iff_toReal_le _ _).mp hble.1).trans hcapI.1)
    have hb_cap : fB t ^ 2 ≤ cap.toReal :=
      hb_sq.2.trans (((SInt.ble_iff_toReal_le _ _).mp hble.2).trans hcapI.1)
    exact sq_le_of_mem_Icc_of_sq_le hx ha_cap hb_cap

private theorem checkSqChoiceSignGuard_sound {aJ bJ outJ : Jet2} {signI1 signI2 : DInterval}
    {choice : SqChoiceMode} {fA fB : ℝ → ℝ} {L R : ℝ}
    (h1 : evalSqChoiceChecked aJ bJ signI1 choice = some outJ)
    (h2 : checkSqChoiceSignGuard signI2 choice = true)
    (ha : aJ.EnclosesOn fA L R) (hb : bJ.EnclosesOn fB L R) :
    ∀ t ∈ Set.Icc L R, signI2.mem (fA t + fB t) →
      ∀ x ∈ Set.Icc (fA t) (fB t), x ^ 2 ≤ sqChoiceReal choice (fA t) (fB t) := by
  cases choice with
  | left =>
    unfold checkSqChoiceSignGuard at h2
    have hhi0 : signI2.hi.toReal ≤ 0 := by
      have hb' := (SInt.ble_iff_toReal_le signI2.hi SInt.zero).mp h2
      rwa [SInt.toReal_zero] at hb'
    intro t _ hsum x hx
    exact sq_le_of_mem_Icc_of_sum_nonpos hx (hsum.2.trans hhi0)
  | right =>
    unfold checkSqChoiceSignGuard at h2
    have hlo0 : 0 ≤ signI2.lo.toReal := by
      have hb' := (SInt.ble_iff_toReal_le SInt.zero signI2.lo).mp h2
      rwa [SInt.toReal_zero] at hb'
    intro t _ hsum x hx
    exact sq_le_of_mem_Icc_of_sum_nonneg hx (hlo0.trans hsum.1)
  | const cap =>
    unfold evalSqChoiceChecked at h1
    obtain ⟨hcap_val, h1⟩ := option_ite_bind_some h1
    dsimp only at h1
    obtain ⟨hble, _⟩ := option_ite_some h1
    rw [Bool.and_eq_true] at hble
    have hcapI := DInterval.mem_ofURat hcap_val
    intro t ht _ x hx
    have ha_sq := DInterval.mem_sq (ha.mem_v ht)
    have hb_sq := DInterval.mem_sq (hb.mem_v ht)
    have ha_cap : fA t ^ 2 ≤ cap.toReal :=
      ha_sq.2.trans (((SInt.ble_iff_toReal_le _ _).mp hble.1).trans hcapI.1)
    have hb_cap : fB t ^ 2 ≤ cap.toReal :=
      hb_sq.2.trans (((SInt.ble_iff_toReal_le _ _).mp hble.2).trans hcapI.1)
    exact sq_le_of_mem_Icc_of_sq_le hx ha_cap hb_cap

private theorem enclosesOn_evalModulusJetWithA0Checked
    {a b rhoHi hHi zetaLo c : URat} {jsqI a0I : DInterval} {mode : ModulusMode} {mJet : Jet2}
    (hjsq : jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal))
    (ha0 : a0I.mem fourierProfileA0)
    (h : evalModulusJetWithA0Checked a b rhoHi hHi c jsqI a0I mode = some mJet) :
    mJet.EnclosesOn (modulusModeMajorant rhoHi hHi zetaLo c mode) a.toReal b.toReal ∧
      (∀ {P : ProbabilityMeasure ℝ}, (hP : StandardizedLaw P) →
        thirdAbsoluteMoment P ≤ rhoHi.toReal →
        thirdAbsoluteMoment P + surrogateEta P ≤ rhoHi.toReal + hHi.toReal →
        0 ≤ zetaLo.toReal →
        zetaLo.toReal ≤ surrogateZeta P →
        ∀ t ∈ Set.Icc a.toReal b.toReal,
          ‖marginalCharFun P (c.toReal * t)‖ ≤
            modulusModeMajorant rhoHi hHi zetaLo c mode t) := by
  unfold evalModulusJetWithA0Checked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨ha_val, hb_val⟩, hr_val⟩, hh_val⟩, hc_val⟩, hr_ge1⟩, _⟩
  have hu_enc := Jet2.enclosesOn_scaleVar ha_val hb_val hc_val
  let dURat : URat :=
    ⟨Nat.add (Nat.mul rhoHi.num hHi.den) (Nat.mul hHi.num rhoHi.den),
      Nat.mul rhoHi.den hHi.den⟩
  have hd_val : dURat.valid = true := by
    unfold URat.valid at hr_val hh_val ⊢
    rw [Nat.ble_eq] at hr_val hh_val ⊢
    exact Nat.mul_le_mul hr_val hh_val
  have hd_eq : dURat.toReal = rhoHi.toReal + hHi.toReal := by
    dsimp [dURat, URat.toReal]
    have hrd : (0 : ℝ) < (rhoHi.den : ℝ) := by
      unfold URat.valid at hr_val; rw [Nat.ble_eq] at hr_val
      exact_mod_cast (by omega : 0 < rhoHi.den)
    have hhd : (0 : ℝ) < (hHi.den : ℝ) := by
      unfold URat.valid at hh_val; rw [Nat.ble_eq] at hh_val
      exact_mod_cast (by omega : 0 < hHi.den)
    push_cast
    field_simp [hrd.ne', hhd.ne']
  have hdI : (DInterval.ofURat dURat).mem (rhoHi.toReal + hHi.toReal) :=
    hd_eq ▸ DInterval.mem_ofURat hd_val
  have honeI : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  cases mode with
  | one =>
    injection h with hmJet
    rw [← hmJet]
    refine ⟨Jet2.enclosesOn_const honeI a.toReal b.toReal,
      fun _ _ _ _ _ _ _ => norm_marginalCharFun_le_one _ _⟩
  | line =>
    dsimp (config := { proj := false }) only at h
    have hkapI : (DInterval.ofURat ⟨62, 625⟩).mem fourierProfileKappa := by
      have hm := DInterval.mem_ofURat (q := ⟨62, 625⟩) (by decide)
      simpa [URat.toReal, fourierProfileKappa] using hm
    have hcoeffI := DInterval.mem_mul
      (by simpa using DInterval.mem_mulNat 2 hkapI) hdI
    have hrad := Jet2.enclosesOn_add
      (Jet2.enclosesOn_sub (Jet2.enclosesOn_const honeI _ _) (Jet2.enclosesOn_sq hu_enc))
      (Jet2.enclosesOn_mul (Jet2.enclosesOn_const hcoeffI _ _) (Jet2.enclosesOn_pow hu_enc 3))
    have hsq := Jet2.enclosesOn_sqrtChecked h hrad
    have hfn :
        (fun t => Real.sqrt ((1 - (c.toReal * t) ^ 2) +
          (2 * fourierProfileKappa * (rhoHi.toReal + hHi.toReal)) * (c.toReal * t) ^ 3)) =
          modulusModeMajorant rhoHi hHi zetaLo c .line := by
      ext t; unfold modulusModeMajorant; ring_nf
    rw [hfn] at hsq
    refine ⟨hsq, fun hP _ hD _ _ t ht => ?_⟩
    have hu0 : 0 ≤ c.toReal * t :=
      mul_nonneg c.toReal_nonneg (a.toReal_nonneg.trans ht.1)
    exact hP.norm_marginalCharFun_le_sqrt_line hD hu0
  | curve =>
    dsimp (config := { proj := false }) only at h
    obtain ⟨hdom, h⟩ := option_ite_bind_some h
    simp only [Bool.and_eq_true] at hdom
    rcases hdom with ⟨⟨hdom4, hdom2pi⟩, hdSq_pos⟩
    let z := Jet2.mul (Jet2.const (DInterval.ofURat dURat)) (Jet2.scaleVar a b c)
    have hz_enc : z.EnclosesOn
        (fun t => (rhoHi.toReal + hHi.toReal) * (c.toReal * t)) a.toReal b.toReal :=
      Jet2.enclosesOn_mul (Jet2.enclosesOn_const hdI _ _) hu_enc
    cases hsc : Jet2.sinCosChecked z with
    | none => rw [hsc] at h; simp at h
    | some sc =>
      rcases sc with ⟨_, cosZ⟩
      rw [hsc] at h
      dsimp (config := { proj := false }) only at h
      obtain ⟨_, hcosZ⟩ := Jet2.enclosesOn_sinCosChecked hsc hz_enc
      have hcoeffI := DInterval.mem_divPos hdSq_pos
        (by simpa using DInterval.mem_mulNat 2 ha0) (DInterval.mem_sq hdI)
      have hrad := Jet2.enclosesOn_sub (Jet2.enclosesOn_const honeI _ _)
        (Jet2.enclosesOn_mul (Jet2.enclosesOn_const hcoeffI _ _)
          (Jet2.enclosesOn_sub (Jet2.enclosesOn_const honeI _ _) hcosZ))
      have hsq := Jet2.enclosesOn_sqrtChecked h hrad
      refine ⟨hsq, fun hP _ hD _ _ t ht => ?_⟩
      have hzv := hz_enc.mem_v ht
      have h4_le : 4 ≤ (rhoHi.toReal + hHi.toReal) * (c.toReal * t) := by
        have hb4 := (SInt.ble_iff_toReal_le (DInterval.ofNat 4).lo z.v.lo).mp hdom4
        rw [DInterval.toReal_ofNat_lo] at hb4
        exact (by norm_num : (4 : ℝ) ≤ (4 : Nat)).trans (hb4.trans hzv.1)
      have hle_2pi : (rhoHi.toReal + hHi.toReal) * (c.toReal * t) ≤ 2 * Real.pi := by
        have hb2 := (SInt.ble_iff_toReal_le z.v.hi DInterval.twoPiLoVal).mp hdom2pi
        exact hzv.2.trans (hb2.trans DInterval.twoPiLoVal_le_two_pi)
      have hu0 : 0 ≤ c.toReal * t :=
        mul_nonneg c.toReal_nonneg (a.toReal_nonneg.trans ht.1)
      have hr1 : 1 ≤ rhoHi.toReal := by
        have h1 := URat.toReal_le_of_leVal (by decide) hr_val hr_ge1
        simpa [URat.toReal] using h1
      have hD_pos : 0 < rhoHi.toReal + hHi.toReal := by linarith [hHi.toReal_nonneg]
      have ha0_nn : 0 ≤ fourierProfileA0 := by
        unfold fourierProfileA0 fourierProfileA
        exact div_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one 4))
      have hbound := hP.norm_marginalCharFun_le_sqrt_curve hD_pos hD ha0_nn le_rfl
        hu0 h4_le hle_2pi
      dsimp [modulusModeMajorant]
      rwa [div_mul_eq_mul_div]
  | coord reSq =>
    dsimp (config := { proj := false }) only at h
    obtain ⟨hupi_b, h⟩ := option_ite_bind_some h
    let u := Jet2.scaleVar a b c
    cases hsc : Jet2.sinCosChecked u with
    | none => rw [hsc] at h; simp at h
    | some sc =>
      rcases sc with ⟨_, co⟩
      rw [hsc] at h
      dsimp (config := { proj := false }) only at h
      let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
      let incCoeff := DInterval.divNat (DInterval.ofURat rSub1) 6
      let u3 := Jet2.pow u 3
      let inc := Jet2.mul (Jet2.const incCoeff) u3
      let re := Jet2.add co inc
      cases hsqc : evalSqChoiceChecked co re (DInterval.add co.v re.v) reSq with
      | none => rw [hsqc] at h; simp at h
      | some reSqJ =>
        rw [hsqc] at h
        dsimp (config := { proj := false }) only at h
        obtain ⟨_, hco_enc⟩ := Jet2.enclosesOn_sinCosChecked hsc hu_enc
        have hr_den_le : rhoHi.den ≤ rhoHi.num := by
          unfold URat.leVal at hr_ge1; rw [Nat.ble_eq] at hr_ge1
          change 1 * rhoHi.den ≤ rhoHi.num * 1 at hr_ge1
          omega
        have hrSub1_eq : rSub1.toReal = rhoHi.toReal - 1 := by
          dsimp [rSub1, URat.toReal]
          have hrd : (0 : ℝ) < (rhoHi.den : ℝ) := by
            unfold URat.valid at hr_val; rw [Nat.ble_eq] at hr_val
            exact_mod_cast (by omega : 0 < rhoHi.den)
          change ((rhoHi.num - rhoHi.den : Nat) : ℝ) / (rhoHi.den : ℝ) = _
          rw [Nat.cast_sub hr_den_le]
          field_simp [hrd.ne']
        have hincC : incCoeff.mem ((rhoHi.toReal - 1) / 6) := by
          have hm := DInterval.mem_divNat
            (hrSub1_eq ▸ DInterval.mem_ofURat (q := rSub1) hr_val) (by decide : 1 ≤ 6)
          simpa using hm
        have hu3_enc := Jet2.enclosesOn_pow hu_enc 3
        have hinc_enc : inc.EnclosesOn
            (fun t => (rhoHi.toReal - 1) * (c.toReal * t) ^ 3 / 6) a.toReal b.toReal := by
          have hm := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hincC _ _) hu3_enc
          have hfn : (fun t => (rhoHi.toReal - 1) / 6 * (c.toReal * t) ^ 3) =
              (fun t => (rhoHi.toReal - 1) * (c.toReal * t) ^ 3 / 6) := by
            ext t; ring
          rwa [hfn] at hm
        have hre_enc := Jet2.enclosesOn_add hco_enc hinc_enc
        obtain ⟨_, _, hreSq_enc, hreSq_bound⟩ :=
          evalSqChoiceChecked_sound hsqc hco_enc hre_enc
        have hu6_enc : (Jet2.sq u3).EnclosesOn (fun t => (c.toReal * t) ^ 6) a.toReal b.toReal := by
          have hsq3 := Jet2.enclosesOn_sq hu3_enc
          have hfn6 : (fun t => ((c.toReal * t) ^ 3) ^ 2) = (fun t => (c.toReal * t) ^ 6) := by
            ext t; ring
          rwa [hfn6] at hsq3
        have himag_enc := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hjsq _ _) hu6_enc
        have hrad_enc := Jet2.enclosesOn_add hreSq_enc himag_enc
        have hm_enc := Jet2.enclosesOn_sqrtChecked h hrad_enc
        refine ⟨hm_enc, fun hP hr _ hzeta0 hzeta t ht => ?_⟩
        have huv := hu_enc.mem_v ht
        have hu0 : 0 ≤ c.toReal * t :=
          mul_nonneg c.toReal_nonneg (a.toReal_nonneg.trans ht.1)
        have hupi : c.toReal * t ≤ Real.pi := by
          have hbpi := (SInt.ble_iff_toReal_le u.v.hi DInterval.pi.lo).mp hupi_b
          exact huv.2.trans (hbpi.trans DInterval.mem_pi.1)
        have hsum_mem := DInterval.mem_add (hco_enc.mem_v ht) (hre_enc.mem_v ht)
        exact hP.norm_marginalCharFun_le_coord ⟨hu0, hupi⟩ hr
          (hreSq_bound t ht hsum_mem)
          (hP.im_marginalCharFun_sq_le_cellJsquare_of_zeta_le hr hzeta0 hzeta (c.toReal * t))

private theorem mem_evalModulusMidWithA0Checked
    {mid rhoHi hHi zetaLo c : URat} {jsqI a0I : DInterval} {mode : ModulusMode} {mI : DInterval}
    (hjsq : jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal))
    (ha0 : a0I.mem fourierProfileA0)
    (h : evalModulusMidWithA0Checked mid rhoHi hHi c jsqI a0I mode = some mI) :
    mI.mem (modulusModeMajorant rhoHi hHi zetaLo c mode mid.toReal) := by
  unfold evalModulusMidWithA0Checked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨hmid_val, hr_val⟩, hh_val⟩, hc_val⟩, hr_ge1⟩, hmode_val⟩
  dsimp only at h
  let mc : URat := ⟨Nat.mul mid.num c.num, Nat.mul mid.den c.den⟩
  have hmc_val : mc.valid = true := by
    unfold URat.valid at hmid_val hc_val ⊢
    rw [Nat.ble_eq] at hmid_val hc_val ⊢
    exact Nat.mul_le_mul hmid_val hc_val
  have hmc_eq : mc.toReal = c.toReal * mid.toReal := by
    dsimp [mc, URat.toReal]; push_cast; ring
  have huI : (DInterval.ofURat mc).mem (c.toReal * mid.toReal) :=
    hmc_eq ▸ DInterval.mem_ofURat hmc_val
  let dURat : URat :=
    ⟨Nat.add (Nat.mul rhoHi.num hHi.den) (Nat.mul hHi.num rhoHi.den),
      Nat.mul rhoHi.den hHi.den⟩
  have hd_val : dURat.valid = true := by
    unfold URat.valid at hr_val hh_val ⊢
    rw [Nat.ble_eq] at hr_val hh_val ⊢
    exact Nat.mul_le_mul hr_val hh_val
  have hd_eq : dURat.toReal = rhoHi.toReal + hHi.toReal := by
    dsimp [dURat, URat.toReal]
    have hrd : (0 : ℝ) < (rhoHi.den : ℝ) := by
      unfold URat.valid at hr_val; rw [Nat.ble_eq] at hr_val
      exact_mod_cast (by omega : 0 < rhoHi.den)
    have hhd : (0 : ℝ) < (hHi.den : ℝ) := by
      unfold URat.valid at hh_val; rw [Nat.ble_eq] at hh_val
      exact_mod_cast (by omega : 0 < hHi.den)
    push_cast
    field_simp [hrd.ne', hhd.ne']
  have hdI : (DInterval.ofURat dURat).mem (rhoHi.toReal + hHi.toReal) :=
    hd_eq ▸ DInterval.mem_ofURat hd_val
  have honeI : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  cases mode with
  | one =>
    injection h with hmI
    subst hmI
    simpa [modulusModeMajorant] using honeI
  | line =>
    have hkapI : (DInterval.ofURat ⟨62, 625⟩).mem fourierProfileKappa := by
      have hm := DInterval.mem_ofURat (q := ⟨62, 625⟩) (by decide)
      simpa [URat.toReal, fourierProfileKappa] using hm
    have hcoeffI := DInterval.mem_mul
      (by simpa using DInterval.mem_mulNat 2 hkapI) hdI
    have hu2 := DInterval.mem_sq huI
    have hu3 : (DInterval.mul (DInterval.sq (DInterval.ofURat mc)) (DInterval.ofURat mc)).mem
        ((c.toReal * mid.toReal) ^ 3) := by
      rw [show (c.toReal * mid.toReal) ^ 3 = (c.toReal * mid.toReal) ^ 2 * (c.toReal * mid.toReal) by ring]
      exact DInterval.mem_mul hu2 huI
    have hrad := DInterval.mem_add (DInterval.mem_sub honeI hu2) (DInterval.mem_mul hcoeffI hu3)
    have hsq := (DInterval.mem_sqrtCheckedPos h hrad).1
    have hfn :
        Real.sqrt ((1 - (c.toReal * mid.toReal) ^ 2) +
          (2 * fourierProfileKappa * (rhoHi.toReal + hHi.toReal)) * (c.toReal * mid.toReal) ^ 3) =
          modulusModeMajorant rhoHi hHi zetaLo c .line mid.toReal := by
      unfold modulusModeMajorant; ring_nf
    rwa [hfn] at hsq
  | curve =>
    obtain ⟨hdSq_pos, h⟩ := option_ite_bind_some h
    cases hsc : DInterval.sinCosChecked (DInterval.mul (DInterval.ofURat dURat) (DInterval.ofURat mc)) with
    | none => rw [hsc] at h; cases h
    | some sc =>
      rcases sc with ⟨_, cosZ⟩
      rw [hsc] at h
      dsimp only at h
      obtain ⟨_, hcosZ⟩ := DInterval.mem_sinCosChecked hsc (DInterval.mem_mul hdI huI)
      have hcoeffI := DInterval.mem_divPos hdSq_pos
        (by simpa using DInterval.mem_mulNat 2 ha0) (DInterval.mem_sq hdI)
      have hrad := DInterval.mem_sub honeI
        (DInterval.mem_mul hcoeffI (DInterval.mem_sub honeI hcosZ))
      exact (DInterval.mem_sqrtCheckedPos h hrad).1
  | coord reSq =>
    unfold ModulusMode.valid at hmode_val
    cases hsc : DInterval.sinCosChecked (DInterval.ofURat mc) with
    | none => rw [hsc] at h; cases h
    | some sc =>
      rcases sc with ⟨_, co⟩
      rw [hsc] at h
      dsimp only at h
      obtain ⟨_, hco⟩ := DInterval.mem_sinCosChecked hsc huI
      let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
      have hr_den_le : rhoHi.den ≤ rhoHi.num := by
        unfold URat.leVal at hr_ge1; rw [Nat.ble_eq] at hr_ge1
        change 1 * rhoHi.den ≤ rhoHi.num * 1 at hr_ge1
        omega
      have hrSub1_eq : rSub1.toReal = rhoHi.toReal - 1 := by
        dsimp [rSub1, URat.toReal]
        have hrd : (0 : ℝ) < (rhoHi.den : ℝ) := by
          unfold URat.valid at hr_val; rw [Nat.ble_eq] at hr_val
          exact_mod_cast (by omega : 0 < rhoHi.den)
        change ((rhoHi.num - rhoHi.den : Nat) : ℝ) / (rhoHi.den : ℝ) = _
        rw [Nat.cast_sub hr_den_le]
        field_simp [hrd.ne']
      have hincC : (DInterval.divNat (DInterval.ofURat rSub1) 6).mem ((rhoHi.toReal - 1) / 6) := by
        have hm := DInterval.mem_divNat
          (hrSub1_eq ▸ DInterval.mem_ofURat (q := rSub1) hr_val) (by decide : 1 ≤ 6)
        simpa using hm
      have hu2 := DInterval.mem_sq huI
      have hu3 : (DInterval.mul (DInterval.sq (DInterval.ofURat mc)) (DInterval.ofURat mc)).mem
          ((c.toReal * mid.toReal) ^ 3) := by
        rw [show (c.toReal * mid.toReal) ^ 3 = (c.toReal * mid.toReal) ^ 2 * (c.toReal * mid.toReal) by ring]
        exact DInterval.mem_mul hu2 huI
      have hinc :
          (DInterval.mul (DInterval.divNat (DInterval.ofURat rSub1) 6)
            (DInterval.mul (DInterval.sq (DInterval.ofURat mc)) (DInterval.ofURat mc))).mem
          ((rhoHi.toReal - 1) * (c.toReal * mid.toReal) ^ 3 / 6) := by
        have hm := DInterval.mem_mul hincC hu3
        rwa [show (rhoHi.toReal - 1) / 6 * (c.toReal * mid.toReal) ^ 3 =
          (rhoHi.toReal - 1) * (c.toReal * mid.toReal) ^ 3 / 6 by ring] at hm
      have hre := DInterval.mem_add hco hinc
      have hreSq := mem_evalSqChoiceDI hmode_val hco hre
      have hu6 :
          (DInterval.sq (DInterval.mul (DInterval.sq (DInterval.ofURat mc)) (DInterval.ofURat mc))).mem
            ((c.toReal * mid.toReal) ^ 6) := by
        rw [show (c.toReal * mid.toReal) ^ 6 = ((c.toReal * mid.toReal) ^ 3) ^ 2 by ring]
        exact DInterval.mem_sq hu3
      have hrad := DInterval.mem_add hreSq (DInterval.mem_mul hjsq hu6)
      exact (DInterval.mem_sqrtCheckedPos h hrad).1

private theorem prawitzGeomSum_succ (k : Nat) (m g : ℝ) :
    prawitzGeomSum (k + 1) m g = m * prawitzGeomSum k m g + g ^ k := by
  unfold prawitzGeomSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
  have hsum :
      (∑ x ∈ Finset.range k, m ^ (x + 1) * g ^ (k - (x + 1))) =
        m * ∑ x ∈ Finset.range k, m ^ x * g ^ (k - 1 - x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsub : k - (x + 1) = k - 1 - x := by omega
    rw [hsub, pow_succ']
    ring
  rw [hsum, add_comm]

private theorem prawitzGeomSum_two_mul (k : Nat) (m g : ℝ) :
    prawitzGeomSum (2 * k) m g = (m ^ k + g ^ k) * prawitzGeomSum k m g := by
  by_cases hk0 : k = 0
  · subst hk0; simp [prawitzGeomSum]
  · have h2k : 2 * k = k + k := Nat.two_mul k
    unfold prawitzGeomSum
    rw [h2k, Finset.sum_range_add]
    have hs1 :
        (∑ x ∈ Finset.range k, m ^ x * g ^ (k + k - 1 - x)) =
          g ^ k * ∑ x ∈ Finset.range k, m ^ x * g ^ (k - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x < k := Finset.mem_range.mp hx
      have hsub : k + k - 1 - x = (k - 1 - x) + k := by omega
      rw [hsub, pow_add]
      ring
    have hs2 :
        (∑ x ∈ Finset.range k, m ^ (k + x) * g ^ (k + k - 1 - (k + x))) =
          m ^ k * ∑ x ∈ Finset.range k, m ^ x * g ^ (k - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : k + k - 1 - (k + x) = k - 1 - x := by omega
      rw [hsub, pow_add]
      ring
    rw [hs1, hs2]
    ring

private def GeomPowJet.Encloses (A : GeomPowJet) (n : Nat) (M G : ℝ → ℝ) (L R : ℝ) : Prop :=
  A.s.EnclosesOn (fun t => prawitzGeomSum n (M t) (G t)) L R ∧
    A.mPow.EnclosesOn (fun t => M t ^ n) L R ∧
    A.gPow.EnclosesOn (fun t => G t ^ n) L R

private theorem GeomPowJet.double_encloses {A : GeomPowJet} {k : Nat} {M G : ℝ → ℝ} {L R : ℝ}
    (hA : A.Encloses k M G L R) :
    A.double.Encloses (2 * k) M G L R := by
  rcases hA with ⟨hs, hm, hg⟩
  refine ⟨?_, ?_, ?_⟩
  · have hmul := Jet2.enclosesOn_mul (Jet2.enclosesOn_add hm hg) hs
    have hfn : (fun t => (M t ^ k + G t ^ k) * prawitzGeomSum k (M t) (G t)) =
        (fun t => prawitzGeomSum (2 * k) (M t) (G t)) :=
      funext fun t => (prawitzGeomSum_two_mul k (M t) (G t)).symm
    rwa [hfn] at hmul
  · have hsq := Jet2.enclosesOn_sq hm
    have hfn : (fun t => (M t ^ k) ^ 2) = (fun t => M t ^ (2 * k)) := by ext t; ring
    rwa [hfn] at hsq
  · have hsq := Jet2.enclosesOn_sq hg
    have hfn : (fun t => (G t ^ k) ^ 2) = (fun t => G t ^ (2 * k)) := by ext t; ring
    rwa [hfn] at hsq

private theorem GeomPowJet.step_encloses {mJ gJ : Jet2} {A : GeomPowJet} {k : Nat}
    {M G : ℝ → ℝ} {L R : ℝ}
    (hmJ : mJ.EnclosesOn M L R) (hgJ : gJ.EnclosesOn G L R)
    (hA : A.Encloses k M G L R) :
    (GeomPowJet.step mJ gJ A).Encloses (k + 1) M G L R := by
  rcases hA with ⟨hs, hm, hg⟩
  refine ⟨?_, ?_, ?_⟩
  · have hadd := Jet2.enclosesOn_add (Jet2.enclosesOn_mul hmJ hs) hg
    have hfn : (fun t => M t * prawitzGeomSum k (M t) (G t) + G t ^ k) =
        (fun t => prawitzGeomSum (k + 1) (M t) (G t)) :=
      funext fun t => (prawitzGeomSum_succ k (M t) (G t)).symm
    rwa [hfn] at hadd
  · have hmul := Jet2.enclosesOn_mul hmJ hm
    have hfn : (fun t => M t * M t ^ k) = (fun t => M t ^ (k + 1)) := by ext t; ring
    rwa [hfn] at hmul
  · have hmul := Jet2.enclosesOn_mul hgJ hg
    have hfn : (fun t => G t * G t ^ k) = (fun t => G t ^ (k + 1)) := by ext t; ring
    rwa [hfn] at hmul

private theorem geomPowJetAux_encloses {fuel n : Nat} (hfn : n ≤ fuel)
    {mJ gJ : Jet2} {M G : ℝ → ℝ} {L R : ℝ}
    (hmJ : mJ.EnclosesOn M L R) (hgJ : gJ.EnclosesOn G L R) :
    (geomPowJetAux fuel mJ gJ n).Encloses n M G L R := by
  have hz : (Jet2.const DInterval.zero).EnclosesOn (fun _ => (0 : ℝ)) L R :=
    Jet2.enclosesOn_const DInterval.mem_zero L R
  have ho : (Jet2.const (DInterval.ofNat 1)).EnclosesOn (fun _ => (1 : ℝ)) L R :=
    Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) L R
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hfn
    subst hn0
    exact ⟨hz, ho, ho⟩
  | succ fuel' ih =>
    unfold geomPowJetAux
    by_cases hn0 : n = 0
    · subst hn0
      have hb0 : Nat.beq 0 0 = true := rfl
      rw [hb0]; simp only [↓reduceIte]
      exact ⟨hz, ho, ho⟩
    · have hb0 : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun h => hn0 (Nat.eq_of_beq_eq_true h)
      rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hn1 : n = 1
      · subst hn1
        have hb1 : Nat.beq 1 1 = true := rfl
        rw [hb1]; simp only [↓reduceIte]
        have hs1 : (fun _ : ℝ => (1 : ℝ)) = (fun t => prawitzGeomSum 1 (M t) (G t)) := by
          ext t; simp [prawitzGeomSum]
        refine ⟨hs1 ▸ ho, by simpa using hmJ, by simpa using hgJ⟩
      · have hb1 : Nat.beq n 1 = false :=
          Bool.eq_false_iff.mpr fun h => hn1 (Nat.eq_of_beq_eq_true h)
        rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hdiv_le : Nat.div n 2 ≤ fuel' := by
          change n / 2 ≤ fuel'; omega
        have hhalf := GeomPowJet.double_encloses (ih hdiv_le)
        by_cases heven : n % 2 = 0
        · have hbe : Nat.beq (Nat.mod n 2) 0 = true := by
            change Nat.beq (n % 2) 0 = true; rw [heven]; rfl
          rw [hbe]; simp only [↓reduceIte]
          have hn_eq : 2 * Nat.div n 2 = n := by change 2 * (n / 2) = n; omega
          rwa [hn_eq] at hhalf
        · have hbo : Nat.beq (Nat.mod n 2) 0 = false :=
            Bool.eq_false_iff.mpr fun h => heven (Nat.eq_of_beq_eq_true h)
          rw [hbo]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep := GeomPowJet.step_encloses hmJ hgJ hhalf
          have hn_eq : 2 * Nat.div n 2 + 1 = n := by change 2 * (n / 2) + 1 = n; omega
          rwa [hn_eq] at hstep

private theorem geomPowJet_encloses {mJ gJ : Jet2} {M G : ℝ → ℝ} {L R : ℝ}
    (hmJ : mJ.EnclosesOn M L R) (hgJ : gJ.EnclosesOn G L R) (n : Nat) :
    (geomPowJet mJ gJ n).Encloses n M G L R :=
  geomPowJetAux_encloses le_rfl hmJ hgJ

private def GeomPowDI.Mem (A : GeomPowDI) (n : Nat) (m g : ℝ) : Prop :=
  A.s.mem (prawitzGeomSum n m g) ∧ A.mPow.mem (m ^ n) ∧ A.gPow.mem (g ^ n)

private theorem GeomPowDI.double_mem {A : GeomPowDI} {k : Nat} {m g : ℝ}
    (hA : A.Mem k m g) :
    A.double.Mem (2 * k) m g := by
  rcases hA with ⟨hs, hm, hg⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [prawitzGeomSum_two_mul]
    exact DInterval.mem_mul (DInterval.mem_add hm hg) hs
  · rw [show m ^ (2 * k) = (m ^ k) ^ 2 by ring]
    exact DInterval.mem_sq hm
  · rw [show g ^ (2 * k) = (g ^ k) ^ 2 by ring]
    exact DInterval.mem_sq hg

private theorem GeomPowDI.step_mem {mI gI : DInterval} {A : GeomPowDI} {k : Nat} {m g : ℝ}
    (hmI : mI.mem m) (hgI : gI.mem g) (hA : A.Mem k m g) :
    (GeomPowDI.step mI gI A).Mem (k + 1) m g := by
  rcases hA with ⟨hs, hm, hg⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [prawitzGeomSum_succ]
    exact DInterval.mem_add (DInterval.mem_mul hmI hs) hg
  · rw [pow_succ']
    exact DInterval.mem_mul hmI hm
  · rw [pow_succ']
    exact DInterval.mem_mul hgI hg

private theorem geomPowDIAux_mem {fuel n : Nat} (hfn : n ≤ fuel)
    {mI gI : DInterval} {m g : ℝ} (hmI : mI.mem m) (hgI : gI.mem g) :
    (geomPowDIAux fuel mI gI n).Mem n m g := by
  have hz : DInterval.zero.mem (0 : ℝ) := DInterval.mem_zero
  have ho : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hfn
    subst hn0
    exact ⟨hz, ho, ho⟩
  | succ fuel' ih =>
    unfold geomPowDIAux
    by_cases hn0 : n = 0
    · subst hn0
      have hb0 : Nat.beq 0 0 = true := rfl
      rw [hb0]; simp only [↓reduceIte]
      exact ⟨hz, ho, ho⟩
    · have hb0 : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun h => hn0 (Nat.eq_of_beq_eq_true h)
      rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hn1 : n = 1
      · subst hn1
        have hb1 : Nat.beq 1 1 = true := rfl
        rw [hb1]; simp only [↓reduceIte]
        have hs1 : (1 : ℝ) = prawitzGeomSum 1 m g := by simp [prawitzGeomSum]
        refine ⟨hs1 ▸ ho, by simpa using hmI, by simpa using hgI⟩
      · have hb1 : Nat.beq n 1 = false :=
          Bool.eq_false_iff.mpr fun h => hn1 (Nat.eq_of_beq_eq_true h)
        rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hdiv_le : Nat.div n 2 ≤ fuel' := by
          change n / 2 ≤ fuel'; omega
        have hhalf := GeomPowDI.double_mem (ih hdiv_le)
        by_cases heven : n % 2 = 0
        · have hbe : Nat.beq (Nat.mod n 2) 0 = true := by
            change Nat.beq (n % 2) 0 = true; rw [heven]; rfl
          rw [hbe]; simp only [↓reduceIte]
          have hn_eq : 2 * Nat.div n 2 = n := by change 2 * (n / 2) = n; omega
          rwa [hn_eq] at hhalf
        · have hbo : Nat.beq (Nat.mod n 2) 0 = false :=
            Bool.eq_false_iff.mpr fun h => heven (Nat.eq_of_beq_eq_true h)
          rw [hbo]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep := GeomPowDI.step_mem hmI hgI hhalf
          have hn_eq : 2 * Nat.div n 2 + 1 = n := by change 2 * (n / 2) + 1 = n; omega
          rwa [hn_eq] at hstep

private theorem geomPowDI_mem {mI gI : DInterval} {m g : ℝ}
    (hmI : mI.mem m) (hgI : gI.mem g) (n : Nat) :
    (geomPowDI mI gI n).Mem n m g :=
  geomPowDIAux_mem le_rfl hmI hgI

private def lowErrMajorant (rhoHi zetaLo c : URat) (errSq : SqChoiceMode) (t : ℝ) : ℝ :=
  let u := c.toReal * t
  let diff := Real.cos u - Real.exp (-u ^ 2 / 2)
  let shift := diff + (rhoHi.toReal - 1) * u ^ 3 / 6
  Real.sqrt
    (sqChoiceReal errSq diff shift +
      prawitzCellJsquare rhoHi.toReal zetaLo.toReal * u ^ 6)

private theorem bc_le_one_of_cosSubGaussianChecked {a b c : URat} {p : Jet2 × DInterval}
    (h : Jet2.cosSubGaussianChecked a b c = some p) :
    c.toReal * b.toReal ≤ 1 := by
  unfold Jet2.cosSubGaussianChecked at h
  obtain ⟨hg, _⟩ := option_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨_, hb_val⟩, hc_val⟩, _⟩, _⟩, hbc_le⟩
  let bc : URat := ⟨Nat.mul b.num c.num, Nat.mul b.den c.den⟩
  have hbc_val : bc.valid = true := by
    unfold URat.valid at hb_val hc_val ⊢
    rw [Nat.ble_eq] at hb_val hc_val ⊢
    exact Nat.mul_le_mul hb_val hc_val
  have hbc_eq : bc.toReal = c.toReal * b.toReal := by
    dsimp [bc, URat.toReal]
    push_cast
    ring
  have hle := URat.toReal_le_of_leVal hbc_val (by decide) hbc_le
  rw [hbc_eq] at hle
  simpa [URat.toReal] using hle

private theorem buildLowFullJets_encloses
    {L R rhoHi hHi zetaLo c : URat} {jsqI a0I : DInterval}
    {modMode : ModulusMode} {kerMode : KernelMode} {errSq : SqChoiceMode}
    {mJ kJ corrJ errJ gJ : Jet2}
    (hL_val : L.valid = true) (hR_val : R.valid = true)
    (hr_val : rhoHi.valid = true) (hc_val : c.valid = true)
    (hr_ge1 : URat.leVal ⟨1, 1⟩ rhoHi = true)
    (hjsq : jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal))
    (ha0 : a0I.mem fourierProfileA0)
    (heval : buildLowFullJets L R rhoHi hHi c jsqI a0I modMode kerMode errSq =
      some (mJ, kJ, corrJ, errJ, gJ)) :
    mJ.EnclosesOn (modulusModeMajorant rhoHi hHi zetaLo c modMode) L.toReal R.toReal ∧
      kJ.EnclosesOn (kernelModeMajorant kerMode) L.toReal R.toReal ∧
      corrJ.EnclosesOn kernelNormalCorrMajorant L.toReal R.toReal ∧
      errJ.EnclosesOn (lowErrMajorant rhoHi zetaLo c errSq) L.toReal R.toReal ∧
      gJ.EnclosesOn (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2)) L.toReal R.toReal ∧
      (∀ t ∈ Set.Icc L.toReal R.toReal, ‖prawitzKernelK2 t‖ ≤ kernelModeMajorant kerMode t) ∧
      (∀ t ∈ Set.Icc L.toReal R.toReal,
        ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤
          kernelNormalCorrMajorant t) ∧
      (∀ {P : ProbabilityMeasure ℝ}, (hP : StandardizedLaw P) →
        thirdAbsoluteMoment P ≤ rhoHi.toReal →
        thirdAbsoluteMoment P + surrogateEta P ≤ rhoHi.toReal + hHi.toReal →
        0 ≤ zetaLo.toReal → zetaLo.toReal ≤ surrogateZeta P →
        ∀ t ∈ Set.Icc L.toReal R.toReal,
          ‖marginalCharFun P (c.toReal * t)‖ ≤
            modulusModeMajorant rhoHi hHi zetaLo c modMode t) ∧
      (∀ {P : ProbabilityMeasure ℝ}, (hP : StandardizedLaw P) →
        thirdAbsoluteMoment P ≤ rhoHi.toReal →
        0 ≤ zetaLo.toReal → zetaLo.toReal ≤ surrogateZeta P →
        ∀ t ∈ Set.Icc L.toReal R.toReal,
          ‖marginalCharFun P (c.toReal * t) -
              (Real.exp (-(c.toReal * t) ^ 2 / 2) : ℂ)‖ ≤
            lowErrMajorant rhoHi zetaLo c errSq t) := by
  unfold buildLowFullJets at heval
  split at heval; swap; · cases heval
  rename_i mJ' kJ' corrJ' diffJ divCube hm hk hcorr hcsg
  dsimp (config := { proj := false }) only at heval
  split at heval; · cases heval
  rename_i gJ' hg
  obtain ⟨hsq2, heval⟩ := option_ite_bind_some heval
  split at heval; · cases heval
  rename_i errSqJ hsq1
  split at heval; · cases heval
  rename_i errJ' hsq
  cases heval
  have hu_enc := Jet2.enclosesOn_scaleVar hL_val hR_val hc_val
  obtain ⟨hm_enc, hm_bound⟩ := enclosesOn_evalModulusJetWithA0Checked hjsq ha0 hm
  obtain ⟨hk_enc, hk_bound⟩ := Jet2.enclosesOn_kernelModeMajorant hk
  obtain ⟨hcorr_enc, hcorr_bound⟩ := Jet2.enclosesOn_kernelNormalCorrMajorant hcorr
  obtain ⟨hdiff_enc, _⟩ := Jet2.enclosesOn_cosSubGaussianChecked hcsg
  have hbc_le1 := bc_le_one_of_cosSubGaussianChecked hcsg
  have hu2h_enc : (Jet2.divNat (Jet2.sq (Jet2.scaleVar L R c)) 2).EnclosesOn
      (fun t => (c.toReal * t) ^ 2 / 2) L.toReal R.toReal := by
    have hd := Jet2.enclosesOn_divNat (Jet2.enclosesOn_sq hu_enc) (by decide : 1 ≤ 2)
    simpa using hd
  have hg_enc : gJ.EnclosesOn
      (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2)) L.toReal R.toReal := by
    have hex := Jet2.enclosesOn_expNegUnitChecked hg hu2h_enc
    have hfn : (fun t => Real.exp (-((c.toReal * t) ^ 2 / 2))) =
        (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2)) := by
      ext t; congr 1; ring
    rwa [hfn] at hex
  have hr_den_le : rhoHi.den ≤ rhoHi.num := by
    unfold URat.leVal at hr_ge1; rw [Nat.ble_eq] at hr_ge1
    change 1 * rhoHi.den ≤ rhoHi.num * 1 at hr_ge1
    omega
  have hrSub1_eq :
      (⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩ : URat).toReal = rhoHi.toReal - 1 := by
    dsimp [URat.toReal]
    have hrd : (0 : ℝ) < (rhoHi.den : ℝ) := by
      unfold URat.valid at hr_val; rw [Nat.ble_eq] at hr_val
      exact_mod_cast (by omega : 0 < rhoHi.den)
    change ((rhoHi.num - rhoHi.den : Nat) : ℝ) / (rhoHi.den : ℝ) = _
    rw [Nat.cast_sub hr_den_le]
    field_simp [hrd.ne']
  have hdd6 :
      (DInterval.divNat
        (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩) 6).mem
      ((rhoHi.toReal - 1) / 6) := by
    have hm6 := DInterval.mem_divNat
      (hrSub1_eq ▸ DInterval.mem_ofURat
        (q := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩) hr_val)
      (by decide : 1 ≤ 6)
    simpa using hm6
  have hu3_enc := Jet2.enclosesOn_pow hu_enc 3
  have hinc_enc :
      (Jet2.mul
        (Jet2.const
          (DInterval.divNat (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩) 6))
        (Jet2.pow (Jet2.scaleVar L R c) 3)).EnclosesOn
      (fun t => (rhoHi.toReal - 1) * (c.toReal * t) ^ 3 / 6) L.toReal R.toReal := by
    have hm_inc := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hdd6 _ _) hu3_enc
    have hfn : (fun t => (rhoHi.toReal - 1) / 6 * (c.toReal * t) ^ 3) =
        (fun t => (rhoHi.toReal - 1) * (c.toReal * t) ^ 3 / 6) := by
      ext t; ring
    rwa [hfn] at hm_inc
  have hshift_enc := Jet2.enclosesOn_add hdiff_enc hinc_enc
  have hu6_enc :
      (Jet2.sq (Jet2.pow (Jet2.scaleVar L R c) 3)).EnclosesOn
        (fun t => (c.toReal * t) ^ 6) L.toReal R.toReal := by
    have hsq3 := Jet2.enclosesOn_sq hu3_enc
    have hfn6 : (fun t => ((c.toReal * t) ^ 3) ^ 2) = (fun t => (c.toReal * t) ^ 6) := by
      ext t; ring
    rwa [hfn6] at hsq3
  have himag_enc := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hjsq _ _) hu6_enc
  obtain ⟨_, _, herrSq1_enc, _⟩ := evalSqChoiceChecked_sound hsq1 hdiff_enc hshift_enc
  have hsq2_bound := checkSqChoiceSignGuard_sound hsq1 hsq2 hdiff_enc hshift_enc
  have herr_enc := Jet2.enclosesOn_sqrtChecked hsq
    (Jet2.enclosesOn_add herrSq1_enc himag_enc)
  refine ⟨hm_enc, hk_enc, hcorr_enc, herr_enc, hg_enc,
    hk_bound, hcorr_bound, hm_bound, fun {P} hP hr hzeta0 hzeta t ht => ?_⟩
  have hu0 : 0 ≤ c.toReal * t :=
    mul_nonneg c.toReal_nonneg (L.toReal_nonneg.trans ht.1)
  have hupi : c.toReal * t ≤ Real.pi := by
    have hct_le1 : c.toReal * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left ht.2 c.toReal_nonneg).trans hbc_le1
    exact hct_le1.trans (by linarith [Real.two_le_pi])
  have hdsum_mem := DInterval.mem_add (hdiff_enc.mem_v ht) (hshift_enc.mem_v ht)
  exact hP.norm_marginalCharFun_sub_exp_le_coord ⟨hu0, hupi⟩ hr
    (hsq2_bound t ht hdsum_mem)
    (hP.im_marginalCharFun_sq_le_cellJsquare_of_zeta_le
      hr hzeta0 hzeta (c.toReal * t))

private theorem buildLowMidVals_mem
    {mid rhoHi hHi zetaLo c : URat} {jsqI a0I : DInterval}
    {modMode : ModulusMode} {kerMode : KernelMode} {errSq : SqChoiceMode}
    {mI kI corrI errI gI : DInterval}
    (hmid_val : mid.valid = true) (hr_val : rhoHi.valid = true)
    (hc_val : c.valid = true) (hr_ge1 : URat.leVal ⟨1, 1⟩ rhoHi = true)
    (hjsq : jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal))
    (ha0 : a0I.mem fourierProfileA0)
    (heval : buildLowMidVals mid rhoHi hHi c jsqI a0I modMode kerMode errSq =
      some (mI, kI, corrI, errI, gI)) :
    mI.mem (modulusModeMajorant rhoHi hHi zetaLo c modMode mid.toReal) ∧
      kI.mem (kernelModeMajorant kerMode mid.toReal) ∧
      corrI.mem (kernelNormalCorrMajorant mid.toReal) ∧
      errI.mem (lowErrMajorant rhoHi zetaLo c errSq mid.toReal) ∧
      gI.mem (Real.exp (-(c.toReal * mid.toReal) ^ 2 / 2)) := by
  unfold buildLowMidVals at heval
  obtain ⟨herr_val, heval⟩ := option_ite_bind_some heval
  split at heval; swap; · cases heval
  rename_i mI' kI' corrI' diffI hm hk hcorr hcsg
  dsimp only at heval
  split at heval; · cases heval
  rename_i gI' hg
  split at heval; · cases heval
  rename_i errI' hsq
  cases heval
  have hm_mem := mem_evalModulusMidWithA0Checked hjsq ha0 hm
  have hk_mem := DInterval.mem_kernelModeMidChecked hk
  have hcorr_mem := DInterval.mem_kernelNormalCorrMidChecked hcorr
  have hdiff_mem := DInterval.mem_cosSubGaussianMidChecked hcsg
  let mc : URat := ⟨Nat.mul mid.num c.num, Nat.mul mid.den c.den⟩
  have hmc_val : mc.valid = true := by
    unfold URat.valid at hmid_val hc_val ⊢
    rw [Nat.ble_eq] at hmid_val hc_val ⊢
    exact Nat.mul_le_mul hmid_val hc_val
  have hmc_eq : mc.toReal = c.toReal * mid.toReal := by
    dsimp [mc, URat.toReal]; push_cast; ring
  have huI : (DInterval.ofURat mc).mem (c.toReal * mid.toReal) :=
    hmc_eq ▸ DInterval.mem_ofURat hmc_val
  have hu2 := DInterval.mem_sq huI
  have hu2Half : (DInterval.divNat (DInterval.sq (DInterval.ofURat mc)) 2).mem
      ((c.toReal * mid.toReal) ^ 2 / 2) := by
    simpa using DInterval.mem_divNat hu2 (by decide : 1 ≤ 2)
  have hg_mem : gI.mem (Real.exp (-(c.toReal * mid.toReal) ^ 2 / 2)) := by
    have hex := DInterval.mem_expNegUnitChecked hg hu2Half
    rwa [show -((c.toReal * mid.toReal) ^ 2 / 2) = -(c.toReal * mid.toReal) ^ 2 / 2 by ring] at hex
  have hr_den_le : rhoHi.den ≤ rhoHi.num := by
    unfold URat.leVal at hr_ge1; rw [Nat.ble_eq] at hr_ge1
    change 1 * rhoHi.den ≤ rhoHi.num * 1 at hr_ge1
    omega
  have hrSub1_eq :
      (⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩ : URat).toReal = rhoHi.toReal - 1 := by
    dsimp [URat.toReal]
    have hrd : (0 : ℝ) < (rhoHi.den : ℝ) := by
      unfold URat.valid at hr_val; rw [Nat.ble_eq] at hr_val
      exact_mod_cast (by omega : 0 < rhoHi.den)
    change ((rhoHi.num - rhoHi.den : Nat) : ℝ) / (rhoHi.den : ℝ) = _
    rw [Nat.cast_sub hr_den_le]
    field_simp [hrd.ne']
  have hdd6 :
      (DInterval.divNat
        (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩) 6).mem
      ((rhoHi.toReal - 1) / 6) := by
    have hm6 := DInterval.mem_divNat
      (hrSub1_eq ▸ DInterval.mem_ofURat
        (q := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩) hr_val)
      (by decide : 1 ≤ 6)
    simpa using hm6
  have hu3 : (DInterval.mul (DInterval.sq (DInterval.ofURat mc)) (DInterval.ofURat mc)).mem
      ((c.toReal * mid.toReal) ^ 3) := by
    rw [show (c.toReal * mid.toReal) ^ 3 =
      (c.toReal * mid.toReal) ^ 2 * (c.toReal * mid.toReal) by ring]
    exact DInterval.mem_mul hu2 huI
  have hinc :
      (DInterval.mul
        (DInterval.divNat (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩) 6)
        (DInterval.mul (DInterval.sq (DInterval.ofURat mc)) (DInterval.ofURat mc))).mem
      ((rhoHi.toReal - 1) * (c.toReal * mid.toReal) ^ 3 / 6) := by
    have hm_inc := DInterval.mem_mul hdd6 hu3
    rwa [show (rhoHi.toReal - 1) / 6 * (c.toReal * mid.toReal) ^ 3 =
      (rhoHi.toReal - 1) * (c.toReal * mid.toReal) ^ 3 / 6 by ring] at hm_inc
  have hshift := DInterval.mem_add hdiff_mem hinc
  have herrSq := mem_evalSqChoiceDI herr_val hdiff_mem hshift
  have hu6 :
      (DInterval.sq
        (DInterval.mul (DInterval.sq (DInterval.ofURat mc)) (DInterval.ofURat mc))).mem
      ((c.toReal * mid.toReal) ^ 6) := by
    rw [show (c.toReal * mid.toReal) ^ 6 = ((c.toReal * mid.toReal) ^ 3) ^ 2 by ring]
    exact DInterval.mem_sq hu3
  have hrad := DInterval.mem_add herrSq (DInterval.mem_mul hjsq hu6)
  have herr_mem := (DInterval.mem_sqrtCheckedPos hsq hrad).1
  exact ⟨hm_mem, hk_mem, hcorr_mem, herr_mem, hg_mem⟩

private def GeomPowJet.EnclosesSG (A : GeomPowJet) (n : Nat) (M G : ℝ → ℝ) (L R : ℝ) : Prop :=
  A.s.EnclosesOn (fun t => prawitzGeomSum n (M t) (G t)) L R ∧
    A.gPow.EnclosesOn (fun t => G t ^ n) L R

private def GeomPowDI.MemSG (A : GeomPowDI) (n : Nat) (m g : ℝ) : Prop :=
  A.s.mem (prawitzGeomSum n m g) ∧ A.gPow.mem (g ^ n)

private theorem GeomPowJet.stepSG_encloses {mJ gJ : Jet2} {A : GeomPowJet} {k : Nat}
    {M G : ℝ → ℝ} {L R : ℝ}
    (hmJ : mJ.EnclosesOn M L R) (hgJ : gJ.EnclosesOn G L R)
    (hA : A.EnclosesSG k M G L R) :
    (GeomPowJet.stepSG mJ gJ A).EnclosesSG (k + 1) M G L R := by
  rcases hA with ⟨hs, hg⟩
  refine ⟨?_, ?_⟩
  · have hadd := Jet2.enclosesOn_add (Jet2.enclosesOn_mul hmJ hs) hg
    have hfn : (fun t => M t * prawitzGeomSum k (M t) (G t) + G t ^ k) =
        (fun t => prawitzGeomSum (k + 1) (M t) (G t)) :=
      funext fun t => (prawitzGeomSum_succ k (M t) (G t)).symm
    rwa [hfn] at hadd
  · have hmul := Jet2.enclosesOn_mul hgJ hg
    have hfn : (fun t => G t * G t ^ k) = (fun t => G t ^ (k + 1)) := by ext t; ring
    rwa [hfn] at hmul

private theorem GeomPowDI.stepSG_mem {mI gI : DInterval} {A : GeomPowDI} {k : Nat} {m g : ℝ}
    (hmI : mI.mem m) (hgI : gI.mem g) (hA : A.MemSG k m g) :
    (GeomPowDI.stepSG mI gI A).MemSG (k + 1) m g := by
  rcases hA with ⟨hs, hg⟩
  refine ⟨?_, ?_⟩
  · rw [prawitzGeomSum_succ]
    exact DInterval.mem_add (DInterval.mem_mul hmI hs) hg
  · rw [pow_succ']
    exact DInterval.mem_mul hgI hg

private def ScalarPow3.Encloses (P : ScalarPow3) (n : Nat) (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  2 ≤ n → ∀ t ∈ Set.Icc a b,
    P.vn2.mem (F t ^ (n - 2)) ∧ P.vn1.mem (F t ^ (n - 1)) ∧ P.vn.mem (F t ^ n)

private theorem ScalarPow3.ofNat_encloses {v : DInterval} {F : ℝ → ℝ} {a b : ℝ}
    (hv : ∀ t ∈ Set.Icc a b, v.mem (F t)) (n : Nat) :
    (ScalarPow3.ofNat v n).Encloses n F a b := by
  intro _ t ht
  unfold ScalarPow3.ofNat
  have hFv := hv t ht
  have hvn2 : (DInterval.pow v (Nat.sub n 2)).mem (F t ^ (n - 2)) :=
    DInterval.mem_pow hFv (n - 2)
  have hvn1 : (DInterval.mul (DInterval.pow v (Nat.sub n 2)) v).mem (F t ^ (n - 1)) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    exact DInterval.mem_mul hvn2 hFv
  have hvn :
      (DInterval.mul (DInterval.mul (DInterval.pow v (Nat.sub n 2)) v) v).mem (F t ^ n) := by
    rw [show n = (n - 1) + 1 by omega, pow_succ]
    exact DInterval.mem_mul hvn1 hFv
  exact ⟨hvn2, hvn1, hvn⟩

private theorem ScalarPow3.step_encloses {v : DInterval} {P : ScalarPow3} {k : Nat}
    {F : ℝ → ℝ} {a b : ℝ}
    (hv : ∀ t ∈ Set.Icc a b, v.mem (F t))
    (hP : P.Encloses k F a b) :
    (ScalarPow3.step v P k).Encloses (k + 1) F a b := by
  unfold ScalarPow3.step
  by_cases hk0 : k = 0
  · subst hk0
    intro hk2
    omega
  · have hb0 : Nat.beq k 0 = false :=
      Bool.eq_false_iff.mpr fun h => hk0 (Nat.eq_of_beq_eq_true h)
    rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : k = 1
    · subst hk1
      have hb1 : Nat.beq 1 1 = true := rfl
      rw [hb1]; simp only [↓reduceIte]
      intro _ t ht
      have hFv := hv t ht
      refine ⟨by simpa using DInterval.mem_ofNat 1, by simpa using hFv, ?_⟩
      simpa [sq] using DInterval.mem_mul hFv hFv
    · have hb1 : Nat.beq k 1 = false :=
        Bool.eq_false_iff.mpr fun h => hk1 (Nat.eq_of_beq_eq_true h)
      rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
      intro _ t ht
      have hk2 : 2 ≤ k := by omega
      obtain ⟨_, hvn1, hvn⟩ := hP hk2 t ht
      have hFv := hv t ht
      refine ⟨?_, ?_, ?_⟩
      · simpa [show k + 1 - 2 = k - 1 by omega] using hvn1
      · simpa [show k + 1 - 1 = k by omega] using hvn
      · rw [pow_succ']
        exact DInterval.mem_mul hFv hvn

private theorem Jet2.enclosesOn_powFromPowers {A : Jet2} {adSq : DInterval} {n : Nat}
    {P : ScalarPow3} {F : ℝ → ℝ} {a b : ℝ}
    (hA : A.EnclosesOn F a b) (hadSq : adSq = DInterval.sq A.d)
    (hP : P.Encloses n F a b) :
    (Jet2.powFromPowers A adSq n P).EnclosesOn (fun t => F t ^ n) a b := by
  subst hadSq
  unfold Jet2.powFromPowers
  by_cases hn0 : n = 0
  · subst hn0
    have hb0 : Nat.beq 0 0 = true := rfl
    rw [hb0]; simp only [↓reduceIte]
    simpa using Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) a b
  · have hb0 : Nat.beq n 0 = false :=
      Bool.eq_false_iff.mpr fun h => hn0 (Nat.eq_of_beq_eq_true h)
    rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hn1 : n = 1
    · subst hn1
      have hb1 : Nat.beq 1 1 = true := rfl
      rw [hb1]; simp only [↓reduceIte]
      simpa using hA
    · have hb1 : Nat.beq n 1 = false :=
        Bool.eq_false_iff.mpr fun h => hn1 (Nat.eq_of_beq_eq_true h)
      rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hn2 : 2 ≤ n := by omega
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
      · obtain ⟨_, hFd, hFdd⟩ := hAm t ht
        obtain ⟨hvn2, hvn1, hvn⟩ := hP hn2 t ht
        have hnVn1 := DInterval.mem_mulNat n hvn1
        have hnn1Vn2 := DInterval.mem_mulNat (n * (n - 1)) hvn2
        exact ⟨hvn,
          DInterval.mem_mul hnVn1 hFd,
          DInterval.mem_add
            (DInterval.mem_mul hnn1Vn2 (DInterval.mem_sq hFd))
            (DInterval.mem_mul hnVn1 hFdd)⟩

private def LowGeomStepState.Valid (st : LowGeomStepState) (n : Nat)
    (M G : ℝ → ℝ) (m g : ℝ) (a b : ℝ) : Prop :=
  st.sF.EnclosesOn (fun t => prawitzGeomSum n (M t) (G t)) a b ∧
    st.gPowF.EnclosesOn (fun t => G t ^ n) a b ∧
    st.gP.Encloses n G a b ∧
    st.gpM.MemSG n m g

private def LowSmoothStepState.Valid (st : LowSmoothStepState) (n : Nat)
    (M G : ℝ → ℝ) (m g : ℝ) (a b : ℝ) : Prop :=
  st.gpF.Encloses n M G a b ∧ st.gpM.Mem n m g

private def HighStepState.Valid (st : HighStepState) (n : Nat)
    (M : ℝ → ℝ) (m : ℝ) (a b : ℝ) : Prop :=
  st.mPowF.EnclosesOn (fun t => M t ^ n) a b ∧
    st.mP.Encloses n M a b ∧
    st.mPowM.mem (m ^ n)

private theorem evalLowGeomOnlySteppedAux_sound
    {P : ProbabilityMeasure ℝ} {a b mid c : ℝ} {wHiMag wSqDiv24HiMag : Nat}
    {M K E C : ℝ → ℝ}
    {mFull gFull kErrFull corrFull : Jet2} {gdSq : DInterval}
    {mMid gMid kErrMid corrMid : DInterval}
    {curN : Nat} {st : LowGeomStepState} {ns : List Nat}
    (hab_le : a ≤ b) (hmid_eq : mid = (a + b) / 2)
    (hw : b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal)
    (hw24 : (b - a) ^ 2 / 24 ≤ (⟨false, wSqDiv24HiMag⟩ : SInt).toReal)
    (hmF_enc : mFull.EnclosesOn M a b)
    (hgF_enc : gFull.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2)) a b)
    (hgdSq : gdSq = DInterval.sq gFull.d)
    (hkErrF_enc : kErrFull.EnclosesOn (fun t => K t * E t) a b)
    (hcorrF_enc : corrFull.EnclosesOn C a b)
    (hmM_mem : mMid.mem (M mid))
    (hgM_mem : gMid.mem (Real.exp (-(c * mid) ^ 2 / 2)))
    (hkErrM_mem : kErrMid.mem (K mid * E mid))
    (hcorrM_mem : corrMid.mem (C mid))
    (hst : st.Valid curN M (fun t => Real.exp (-(c * t) ^ 2 / 2))
      (M mid) (Real.exp (-(c * mid) ^ 2 / 2)) a b)
    (hint1 : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ =>
          ‖prawitzKernelK2 t‖ *
            ‖marginalCharFun P (c * t) ^ n -
              (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖)
        (Set.Ioc a b))
    (hint3 : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ =>
          ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
            Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))
        (Set.Ioc a b))
    (hk_bound : ∀ t ∈ Set.Icc a b, ‖prawitzKernelK2 t‖ ≤ K t)
    (hcorr_bound : ∀ t ∈ Set.Icc a b,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ C t)
    (hm_bound : ∀ t ∈ Set.Icc a b, ‖marginalCharFun P (c * t)‖ ≤ M t)
    (herr_bound : ∀ t ∈ Set.Icc a b,
      ‖marginalCharFun P (c * t) - (Real.exp (-(c * t) ^ 2 / 2) : ℂ)‖ ≤ E t) :
    List.Forall₂
      (fun (n : ℕ) (p : SInt × SInt) =>
        (∫ t in Set.Ioc a b,
          ‖prawitzKernelK2 t‖ *
            ‖marginalCharFun P (c * t) ^ n -
              (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤ p.1.toReal ∧
        (∫ t in Set.Ioc a b,
          ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
            Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) ≤ p.2.toReal)
      ns
      (evalLowGeomOnlySteppedAux mFull gFull kErrFull corrFull gdSq
        mMid gMid kErrMid corrMid wHiMag wSqDiv24HiMag curN st ns) := by
  subst hmid_eq
  induction ns generalizing curN st with
  | nil => exact List.Forall₂.nil
  | cons n rest ih =>
    unfold evalLowGeomOnlySteppedAux
    let st' : LowGeomStepState :=
      if Nat.beq n curN then st
      else if !Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1) then
        let gP1 := ScalarPow3.step gFull.v st.gP curN
        ⟨Jet2.add (Jet2.mul mFull st.sF) st.gPowF,
         Jet2.powFromPowers gFull gdSq n gP1,
         gP1,
         GeomPowDI.stepSG mMid gMid st.gpM⟩
      else
        let gp := geomPowJet mFull gFull n
        let gP1 := ScalarPow3.ofNat gFull.v n
        ⟨gp.s, Jet2.powFromPowers gFull gdSq n gP1, gP1, geomPowDI mMid gMid n⟩
    have hst' : st'.Valid n M (fun t => Real.exp (-(c * t) ^ 2 / 2))
        (M ((a + b) / 2)) (Real.exp (-(c * ((a + b) / 2)) ^ 2 / 2)) a b := by
      dsimp only [st']
      by_cases h1 : Nat.beq n curN = true
      · rw [h1]; simp only [↓reduceIte]
        have heq := Nat.eq_of_beq_eq_true h1
        subst heq; exact hst
      · rw [Bool.eq_false_iff.mpr h1]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1)) = true
        · rw [h2]; simp only [↓reduceIte]
          rw [Bool.and_eq_true] at h2
          have heq : n = curN + 1 := Nat.eq_of_beq_eq_true h2.2
          subst heq
          rcases hst with ⟨hsF, hgPowF, hgP, hgpM⟩
          have hgP1 := ScalarPow3.step_encloses (fun t ht => hgF_enc.mem_v ht) hgP
          have hsF1 : (Jet2.add (Jet2.mul mFull st.sF) st.gPowF).EnclosesOn
              (fun t => prawitzGeomSum (curN + 1) (M t) (Real.exp (-(c * t) ^ 2 / 2))) a b := by
            have hadd := Jet2.enclosesOn_add (Jet2.enclosesOn_mul hmF_enc hsF) hgPowF
            have hfn :
                (fun t => M t * prawitzGeomSum curN (M t) (Real.exp (-(c * t) ^ 2 / 2)) +
                  Real.exp (-(c * t) ^ 2 / 2) ^ curN) =
                (fun t => prawitzGeomSum (curN + 1) (M t) (Real.exp (-(c * t) ^ 2 / 2))) :=
              funext fun t => (prawitzGeomSum_succ curN (M t) (Real.exp (-(c * t) ^ 2 / 2))).symm
            rwa [hfn] at hadd
          exact ⟨hsF1,
            Jet2.enclosesOn_powFromPowers hgF_enc hgdSq hgP1,
            hgP1,
            GeomPowDI.stepSG_mem hmM_mem hgM_mem hgpM⟩
        · rw [Bool.eq_false_iff.mpr h2]; simp only [Bool.false_eq_true, ↓reduceIte]
          have he := geomPowJet_encloses hmF_enc hgF_enc n
          have hgP1 := ScalarPow3.ofNat_encloses (fun t ht => hgF_enc.mem_v ht) n
          have hm := geomPowDI_mem hmM_mem hgM_mem n
          exact ⟨he.1,
            Jet2.enclosesOn_powFromPowers hgF_enc hgdSq hgP1,
            hgP1,
            ⟨hm.1, hm.2.2⟩⟩
    refine List.Forall₂.cons ?_ (ih hst')
    rcases hst' with ⟨hsF, hgPowF, _, hsM, hgPowM⟩
    have huGeom := le_of_quadMulUpper hab_le hw hw24 hkErrF_enc hsF
      (DInterval.mem_mul hkErrM_mem hsM) (hint1 n) fun t ht => by
        have hdiff_b := norm_marginalCharFun_mul_pow_sub_exp_le_geom P n c t
          (hm_bound t ht) (herr_bound t ht)
        have hmul := mul_le_mul (hk_bound t ht) hdiff_b
          (norm_nonneg _) ((norm_nonneg _).trans (hk_bound t ht))
        simpa only [prawitzGeomSum, mul_assoc] using hmul
    have huNorm := le_of_quadMulUpper hab_le hw hw24 hcorrF_enc hgPowF
      (DInterval.mem_mul hcorrM_mem hgPowM) (hint3 n) fun t ht => by
        have hexp_eq : Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) =
            Real.exp (-(c * t) ^ 2 / 2) ^ n := by
          rw [← Real.exp_nat_mul]
          exact congrArg Real.exp (by ring)
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_right (hcorr_bound t ht) (by positivity)
    exact ⟨huGeom, huNorm⟩

private theorem evalLowSmoothSteppedAux_sound
    {P : ProbabilityMeasure ℝ} {a b mid c : ℝ} {wHiMag wSqDiv24HiMag : Nat}
    {M K E C : ℝ → ℝ}
    {mFull gFull kFull kErrFull corrFull : Jet2}
    {mMid gMid kMid kErrMid corrMid : DInterval}
    {curN : Nat} {st : LowSmoothStepState} {ns : List Nat}
    (hab_le : a ≤ b) (hmid_eq : mid = (a + b) / 2)
    (hw : b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal)
    (hw24 : (b - a) ^ 2 / 24 ≤ (⟨false, wSqDiv24HiMag⟩ : SInt).toReal)
    (hmF_enc : mFull.EnclosesOn M a b)
    (hgF_enc : gFull.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2)) a b)
    (hkF_enc : kFull.EnclosesOn K a b)
    (hkErrF_enc : kErrFull.EnclosesOn (fun t => K t * E t) a b)
    (hcorrF_enc : corrFull.EnclosesOn C a b)
    (hmM_mem : mMid.mem (M mid))
    (hgM_mem : gMid.mem (Real.exp (-(c * mid) ^ 2 / 2)))
    (hkM_mem : kMid.mem (K mid))
    (hkErrM_mem : kErrMid.mem (K mid * E mid))
    (hcorrM_mem : corrMid.mem (C mid))
    (hst : st.Valid curN M (fun t => Real.exp (-(c * t) ^ 2 / 2))
      (M mid) (Real.exp (-(c * mid) ^ 2 / 2)) a b)
    (hint1 : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ =>
          ‖prawitzKernelK2 t‖ *
            ‖marginalCharFun P (c * t) ^ n -
              (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖)
        (Set.Ioc a b))
    (hint3 : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ =>
          ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
            Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))
        (Set.Ioc a b))
    (hk_bound : ∀ t ∈ Set.Icc a b, ‖prawitzKernelK2 t‖ ≤ K t)
    (hcorr_bound : ∀ t ∈ Set.Icc a b,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ C t)
    (hm_bound : ∀ t ∈ Set.Icc a b, ‖marginalCharFun P (c * t)‖ ≤ M t)
    (herr_bound : ∀ t ∈ Set.Icc a b,
      ‖marginalCharFun P (c * t) - (Real.exp (-(c * t) ^ 2 / 2) : ℂ)‖ ≤ E t) :
    List.Forall₂
      (fun (n : ℕ) (p : SInt × SInt) =>
        (∫ t in Set.Ioc a b,
          ‖prawitzKernelK2 t‖ *
            ‖marginalCharFun P (c * t) ^ n -
              (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤ p.1.toReal ∧
        (∫ t in Set.Ioc a b,
          ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
            Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) ≤ p.2.toReal)
      ns
      (evalLowSmoothSteppedAux mFull gFull kFull kErrFull corrFull
        mMid gMid kMid kErrMid corrMid wHiMag wSqDiv24HiMag curN st ns) := by
  subst hmid_eq
  induction ns generalizing curN st with
  | nil => exact List.Forall₂.nil
  | cons n rest ih =>
    unfold evalLowSmoothSteppedAux
    let st' : LowSmoothStepState :=
      if Nat.beq n curN then st
      else if !Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1) then
        ⟨GeomPowJet.step mFull gFull st.gpF, GeomPowDI.step mMid gMid st.gpM⟩
      else
        ⟨geomPowJet mFull gFull n, geomPowDI mMid gMid n⟩
    have hst' : st'.Valid n M (fun t => Real.exp (-(c * t) ^ 2 / 2))
        (M ((a + b) / 2)) (Real.exp (-(c * ((a + b) / 2)) ^ 2 / 2)) a b := by
      dsimp only [st']
      by_cases h1 : Nat.beq n curN = true
      · rw [h1]; simp only [↓reduceIte]
        have heq := Nat.eq_of_beq_eq_true h1
        subst heq; exact hst
      · rw [Bool.eq_false_iff.mpr h1]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1)) = true
        · rw [h2]; simp only [↓reduceIte]
          rw [Bool.and_eq_true] at h2
          have heq : n = curN + 1 := Nat.eq_of_beq_eq_true h2.2
          subst heq
          exact ⟨GeomPowJet.step_encloses hmF_enc hgF_enc hst.1,
            GeomPowDI.step_mem hmM_mem hgM_mem hst.2⟩
        · rw [Bool.eq_false_iff.mpr h2]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨geomPowJet_encloses hmF_enc hgF_enc n,
            geomPowDI_mem hmM_mem hgM_mem n⟩
    refine List.Forall₂.cons ?_ (ih hst')
    rcases hst' with ⟨⟨hsF, hmPowF, hgPowF⟩, ⟨hsM, hmPowM, hgPowM⟩⟩
    have huGeom := le_of_quadMulUpper hab_le hw hw24 hkErrF_enc hsF
      (DInterval.mem_mul hkErrM_mem hsM) (hint1 n) fun t ht => by
        have hdiff_b := norm_marginalCharFun_mul_pow_sub_exp_le_geom P n c t
          (hm_bound t ht) (herr_bound t ht)
        have hmul := mul_le_mul (hk_bound t ht) hdiff_b
          (norm_nonneg _) ((norm_nonneg _).trans (hk_bound t ht))
        simpa only [prawitzGeomSum, mul_assoc] using hmul
    have huTri := le_of_quadMulUpper hab_le hw hw24 hkF_enc
      (Jet2.enclosesOn_add hmPowF hgPowF)
      (DInterval.mem_mul hkM_mem (DInterval.mem_add hmPowM hgPowM))
      (hint1 n) fun t ht => by
        have hdiff_b := norm_marginalCharFun_mul_pow_sub_exp_le_triangle P n c t
          (hm_bound t ht)
        exact mul_le_mul (hk_bound t ht) hdiff_b
          (norm_nonneg _) ((norm_nonneg _).trans (hk_bound t ht))
    have huNorm := le_of_quadMulUpper hab_le hw hw24 hcorrF_enc hgPowF
      (DInterval.mem_mul hcorrM_mem hgPowM) (hint3 n) fun t ht => by
        have hexp_eq : Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) =
            Real.exp (-(c * t) ^ 2 / 2) ^ n := by
          rw [← Real.exp_nat_mul]
          exact congrArg Real.exp (by ring)
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_right (hcorr_bound t ht) (by positivity)
    dsimp only
    rw [SInt.toReal_min]
    exact ⟨le_min huGeom huTri, huNorm⟩

private theorem evalLowPanelWithA0Checked_sound
    {ns : List Nat} {rhoHi hHi zetaLo c : URat} {jsqI a0I : DInterval}
    {spec : PrawitzLowPanelSpec} {vals : List (SInt × SInt)}
    (hjsq : jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal))
    (ha0 : a0I.mem fourierProfileA0)
    (heval0 : evalLowPanelWithA0Checked ns rhoHi hHi c jsqI a0I spec = some vals) :
    spec.tL.pos = true ∧ spec.tR.valid = true ∧
      spec.tL.toReal ≤ spec.tR.toReal ∧ spec.tR.toReal ≤ 1 ∧
      ∀ {P : ProbabilityMeasure ℝ}, (hP : StandardizedLaw P) →
        0 < c.toReal →
        thirdAbsoluteMoment P ≤ rhoHi.toReal →
        thirdAbsoluteMoment P + surrogateEta P ≤ rhoHi.toReal + hHi.toReal →
        0 ≤ zetaLo.toReal → zetaLo.toReal ≤ surrogateZeta P →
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
  unfold evalLowPanelWithA0Checked at heval0
  dsimp only [id] at heval0
  obtain ⟨hg, heval⟩ := option_ite_bind_some heval0
  clear heval0
  simp only [Bool.and_eq_true] at hg
  rcases hg with
    ⟨⟨⟨⟨⟨⟨⟨⟨_, ha_pos⟩, hb_val⟩, hr_val⟩, _⟩, hc_val⟩, hr_ge1⟩, hab_lt⟩, hb_lt1⟩
  have ha_val : spec.tL.valid = true := spec.tL.valid_of_pos ha_pos
  obtain ⟨_, hmid_val, _, hmid_eq, _, hw_val, hw_eq, ha_r_pos, hab_r, hb_r_lt1⟩ :=
    midpointAndWidth_props ha_pos hb_val hab_lt hb_lt1
  have hab_le : spec.tL.toReal ≤ spec.tR.toReal := hab_r.le
  have hb_le1 : spec.tR.toReal ≤ 1 := hb_r_lt1.le
  have hsub01 : Set.Ioc spec.tL.toReal spec.tR.toReal ⊆ Set.Ioc 0 1 :=
    fun _ ht => ⟨ha_r_pos.trans ht.1, ht.2.trans hb_le1⟩
  refine ⟨ha_pos, hb_val, hab_le, hb_le1, fun {P} hP hc_pos hr hD hzeta0 hzeta => ?_⟩
  have hint1 : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ =>
          ‖prawitzKernelK2 t‖ *
            ‖marginalCharFun P (c.toReal * t) ^ n -
              (Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) : ℂ)‖)
        (Set.Ioc spec.tL.toReal spec.tR.toReal) :=
    fun n => (hP.integrableOn_prawitzTerm1 n hc_pos ⟨zero_lt_one, le_rfl⟩).mono_set hsub01
  have hint3 : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ =>
          ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
            Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2))
        (Set.Ioc spec.tL.toReal spec.tR.toReal) :=
    fun n => (integrableOn_prawitzTerm3 n c.toReal ⟨zero_lt_one, le_rfl⟩).mono_set hsub01
  cases hsm : spec.smooth with
  | some sm =>
    rcases sm with ⟨modMode, kerMode, errSq⟩
    rw [hsm] at heval
    dsimp only [id] at heval
    cases ns with
    | nil =>
      injection heval with hvals
      subst hvals
      exact List.Forall₂.nil
    | cons n0 nsRest =>
      dsimp only at heval
      split at heval; swap; · cases heval
      rename_i mFull kFull corrFull errFull gFull mMid kMid corrMid errMid gMid hbFull hbMid
      obtain ⟨hw_le, hw24_le⟩ := width_mags_le hab_le hw_val hw_eq
      obtain ⟨hmF_enc, hkF_enc, hcorrF_enc, herrF_enc, hgF_enc,
          hk_bound, hcorr_bound, hm_bound, herr_bound⟩ :=
        buildLowFullJets_encloses ha_val hb_val hr_val hc_val hr_ge1 hjsq ha0 hbFull
      obtain ⟨hmM_mem, hkM_mem, hcorrM_mem, herrM_mem, hgM_mem⟩ :=
        buildLowMidVals_mem hmid_val hr_val hc_val hr_ge1 hjsq ha0 hbMid
      have hgpF0 := geomPowJet_encloses hmF_enc hgF_enc n0
      have hgpM0 := geomPowDI_mem hmM_mem hgM_mem n0
      split at heval
      · injection heval with hvals
        subst hvals
        have hgP0 := ScalarPow3.ofNat_encloses (fun t ht => hgF_enc.mem_v ht) n0
        exact evalLowGeomOnlySteppedAux_sound hab_le hmid_eq hw_le hw24_le
          hmF_enc hgF_enc rfl (Jet2.enclosesOn_mul hkF_enc herrF_enc) hcorrF_enc
          hmM_mem hgM_mem (DInterval.mem_mul hkM_mem herrM_mem) hcorrM_mem
          ⟨hgpF0.1, Jet2.enclosesOn_powFromPowers hgF_enc rfl hgP0, hgP0, ⟨hgpM0.1, hgpM0.2.2⟩⟩
          hint1 hint3 hk_bound hcorr_bound
          (hm_bound hP hr hD hzeta0 hzeta)
          (herr_bound hP hr hzeta0 hzeta)
      · injection heval with hvals
        subst hvals
        exact evalLowSmoothSteppedAux_sound hab_le hmid_eq hw_le hw24_le
          hmF_enc hgF_enc hkF_enc (Jet2.enclosesOn_mul hkF_enc herrF_enc) hcorrF_enc
          hmM_mem hgM_mem hkM_mem (DInterval.mem_mul hkM_mem herrM_mem) hcorrM_mem
          ⟨hgpF0, hgpM0⟩
          hint1 hint3 hk_bound hcorr_bound
          (hm_bound hP hr hD hzeta0 hzeta)
          (herr_bound hP hr hzeta0 hzeta)
  | none =>
    rw [hsm] at heval
    dsimp only [id] at heval
    split at heval; swap; · cases heval
    rename_i kFull corrFull gI hk hcorr hg_exp
    injection heval with hvals
    subst hvals
    have hu_enc := Jet2.enclosesOn_scaleVar ha_val hb_val hc_val
    obtain ⟨hk_enc, hk_bound⟩ := Jet2.enclosesOn_kernelModeMajorant hk
    obtain ⟨hcorr_enc, hcorr_bound⟩ := Jet2.enclosesOn_kernelNormalCorrMajorant hcorr
    have hgI_mem : ∀ t ∈ Set.Icc spec.tL.toReal spec.tR.toReal,
        gI.mem (Real.exp (-(c.toReal * t) ^ 2 / 2)) := by
      intro t ht
      have hhalf := DInterval.mem_divNat
        (DInterval.mem_sq (hu_enc.mem_v ht)) (by decide : 1 ≤ 2)
      have hex := DInterval.mem_expNegUnitChecked hg_exp hhalf
      have heq : -((c.toReal * t) ^ 2 / (2 : Nat)) = -(c.toReal * t) ^ 2 / 2 := by
        norm_num; ring
      rwa [heq] at hex
    induction ns with
    | nil => exact List.Forall₂.nil
    | cons n rest ih =>
      unfold evalLowDarbouxForNs
      refine List.Forall₂.cons ?_ ih
      have huLow := le_of_darbouxSupUpper
        (supHi := (DInterval.mul kFull.v
          (DInterval.add (DInterval.ofNat 1) (DInterval.pow gI n))).hi)
        hab_le hw_val hw_eq (hint1 n) fun t ht => by
        have hgp_mem := DInterval.mem_pow (hgI_mem t ht) n
        have hone_mem : (DInterval.ofNat 1).mem (1 : ℝ) := by
          simpa using DInterval.mem_ofNat 1
        have hprod_mem := DInterval.mem_mul (hk_enc.mem_v ht)
          (DInterval.mem_add hone_mem hgp_mem)
        have htri := norm_marginalCharFun_mul_pow_sub_exp_le_triangle P n c.toReal t
          (norm_marginalCharFun_le_one P (c.toReal * t))
        rw [one_pow] at htri
        have hmul := mul_le_mul (hk_bound t ht) htri
          (norm_nonneg _) ((norm_nonneg _).trans (hk_bound t ht))
        exact hmul.trans hprod_mem.2
      have huNorm := le_of_darbouxSupUpper
        (supHi := (DInterval.mul corrFull.v (DInterval.pow gI n)).hi)
        hab_le hw_val hw_eq (hint3 n) fun t ht => by
        have hgp_mem := DInterval.mem_pow (hgI_mem t ht) n
        have hprod_mem := DInterval.mem_mul (hcorr_enc.mem_v ht) hgp_mem
        have hexp_eq : Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) =
            Real.exp (-(c.toReal * t) ^ 2 / 2) ^ n := by
          rw [← Real.exp_nat_mul]
          exact congrArg Real.exp (by ring)
        rw [hexp_eq]
        exact (mul_le_mul_of_nonneg_right (hcorr_bound t ht) (by positivity)).trans
          hprod_mem.2
      exact ⟨huLow, huNorm⟩

private theorem evalHighSmoothSteppedAux_sound
    {P : ProbabilityMeasure ℝ} {a b mid c : ℝ} {wHiMag wSqDiv24HiMag : Nat}
    {M K : ℝ → ℝ}
    {mFull kFull : Jet2} {mdSq mMid kMid : DInterval}
    {curN : Nat} {st : HighStepState} {ns : List Nat}
    (hab_le : a ≤ b) (hmid_eq : mid = (a + b) / 2)
    (hw : b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal)
    (hw24 : (b - a) ^ 2 / 24 ≤ (⟨false, wSqDiv24HiMag⟩ : SInt).toReal)
    (hmF_enc : mFull.EnclosesOn M a b)
    (hmdSq : mdSq = DInterval.sq mFull.d)
    (hkF_enc : kFull.EnclosesOn K a b)
    (hmM_mem : mMid.mem (M mid))
    (hkM_mem : kMid.mem (K mid))
    (hst : st.Valid curN M (M mid) a b)
    (hint2 : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ => ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n)
        (Set.Ioc a b))
    (hk_bound : ∀ t ∈ Set.Icc a b, ‖prawitzKernelK2 t‖ ≤ K t)
    (hm_bound : ∀ t ∈ Set.Icc a b, ‖marginalCharFun P (c * t)‖ ≤ M t) :
    List.Forall₂
      (fun n (uHigh : SInt) =>
        (∫ t in Set.Ioc a b,
          ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) ≤ uHigh.toReal)
      ns
      (evalHighSmoothSteppedAux mFull kFull mdSq mMid kMid wHiMag wSqDiv24HiMag curN st ns) := by
  subst hmid_eq
  induction ns generalizing curN st with
  | nil => exact List.Forall₂.nil
  | cons n rest ih =>
    unfold evalHighSmoothSteppedAux
    let st' : HighStepState :=
      if Nat.beq n curN then st
      else if !Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1) then
        let mP1 := ScalarPow3.step mFull.v st.mP curN
        ⟨Jet2.powFromPowers mFull mdSq n mP1, mP1, DInterval.mul mMid st.mPowM⟩
      else
        let mP1 := ScalarPow3.ofNat mFull.v n
        ⟨Jet2.powFromPowers mFull mdSq n mP1, mP1, DInterval.pow mMid n⟩
    have hst' : st'.Valid n M (M ((a + b) / 2)) a b := by
      dsimp only [st']
      by_cases h1 : Nat.beq n curN = true
      · rw [h1]; simp only [↓reduceIte]
        have heq := Nat.eq_of_beq_eq_true h1
        subst heq; exact hst
      · rw [Bool.eq_false_iff.mpr h1]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!Nat.beq (Nat.mod n 64) 0 && Nat.beq n (Nat.add curN 1)) = true
        · rw [h2]; simp only [↓reduceIte]
          rw [Bool.and_eq_true] at h2
          have heq : n = curN + 1 := Nat.eq_of_beq_eq_true h2.2
          subst heq
          rcases hst with ⟨_, hmP, hmPowM⟩
          have hmP1 := ScalarPow3.step_encloses (fun t ht => hmF_enc.mem_v ht) hmP
          refine ⟨Jet2.enclosesOn_powFromPowers hmF_enc hmdSq hmP1, hmP1, ?_⟩
          rw [pow_succ']
          exact DInterval.mem_mul hmM_mem hmPowM
        · rw [Bool.eq_false_iff.mpr h2]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hmP1 := ScalarPow3.ofNat_encloses (fun t ht => hmF_enc.mem_v ht) n
          exact ⟨Jet2.enclosesOn_powFromPowers hmF_enc hmdSq hmP1, hmP1, DInterval.mem_pow hmM_mem n⟩
    refine List.Forall₂.cons ?_ (ih hst')
    rcases hst' with ⟨hmpF', _, hmpM'⟩
    exact le_of_quadMulUpper hab_le hw hw24 hkF_enc hmpF'
      (DInterval.mem_mul hkM_mem hmpM') (hint2 n) fun t ht => by
        have hmpow := pow_le_pow_left₀ (norm_nonneg _) (hm_bound t ht) n
        exact mul_le_mul (hk_bound t ht) hmpow
          (pow_nonneg (norm_nonneg _) n)
          ((norm_nonneg _).trans (hk_bound t ht))

private theorem evalHighPanelWithA0Checked_sound
    {ns : List Nat} {rhoHi hHi zetaLo c : URat} {jsqI a0I : DInterval}
    {spec : PrawitzHighPanelSpec} {vals : List SInt}
    (hjsq : jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal))
    (ha0 : a0I.mem fourierProfileA0)
    (h : evalHighPanelWithA0Checked ns rhoHi hHi c jsqI a0I spec = some vals) :
    spec.tL.pos = true ∧ spec.tR.valid = true ∧
      spec.tL.toReal ≤ spec.tR.toReal ∧ spec.tR.toReal ≤ 1 ∧
      ∀ {P : ProbabilityMeasure ℝ}, (hP : StandardizedLaw P) →
        thirdAbsoluteMoment P ≤ rhoHi.toReal →
        thirdAbsoluteMoment P + surrogateEta P ≤ rhoHi.toReal + hHi.toReal →
        0 ≤ zetaLo.toReal → zetaLo.toReal ≤ surrogateZeta P →
        List.Forall₂
          (fun n (uHigh : SInt) =>
            (∫ t in Set.Ioc spec.tL.toReal spec.tR.toReal,
              ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n) ≤
              uHigh.toReal)
          ns vals := by
  unfold evalHighPanelWithA0Checked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with
    ⟨⟨⟨⟨⟨⟨⟨⟨_, ha_pos⟩, hb_val⟩, _⟩, _⟩, _⟩, _⟩, hab_lt⟩, hb_lt1⟩
  obtain ⟨_, _, _, hmid_eq, _, hw_val, hw_eq, ha_r_pos, hab_r, hb_r_lt1⟩ :=
    midpointAndWidth_props ha_pos hb_val hab_lt hb_lt1
  have hab_le : spec.tL.toReal ≤ spec.tR.toReal := hab_r.le
  have hb_le1 : spec.tR.toReal ≤ 1 := hb_r_lt1.le
  have hsub_a1 : Set.Ioc spec.tL.toReal spec.tR.toReal ⊆ Set.Ioc spec.tL.toReal 1 :=
    Set.Ioc_subset_Ioc_right hb_le1
  refine ⟨ha_pos, hb_val, hab_le, hb_le1, fun {P} hP hr hD hzeta0 hzeta => ?_⟩
  have hint2 : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ => ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n)
        (Set.Ioc spec.tL.toReal spec.tR.toReal) :=
    fun n =>
      (integrableOn_prawitzTerm2 P n c.toReal ⟨ha_r_pos, hab_le.trans hb_le1⟩).mono_set hsub_a1
  let mw := midpointAndWidth spec.tL spec.tR
  cases hsm : spec.smooth with
  | some sm =>
    rcases sm with ⟨modMode, kerMode⟩
    rw [hsm] at h
    dsimp only at h
    cases ns with
    | nil =>
      injection h with hvals
      subst hvals
      exact List.Forall₂.nil
    | cons n0 nsRest =>
      dsimp only at h
      split at h; swap; · cases h
      rename_i mFull kFull mMid kMid hmF hkF hmM hkM
      injection h with hvals
      subst hvals
      obtain ⟨hw_le, hw24_le⟩ := width_mags_le hab_le hw_val hw_eq
      obtain ⟨hmF_enc, hm_bound⟩ := enclosesOn_evalModulusJetWithA0Checked hjsq ha0 hmF
      obtain ⟨hkF_enc, hk_bound⟩ := Jet2.enclosesOn_kernelModeMajorant hkF
      have hmM_mem := mem_evalModulusMidWithA0Checked hjsq ha0 hmM
      have hkM_mem := DInterval.mem_kernelModeMidChecked hkM
      have hmP0 := ScalarPow3.ofNat_encloses (fun t ht => hmF_enc.mem_v ht) n0
      exact evalHighSmoothSteppedAux_sound hab_le hmid_eq hw_le hw24_le
        hmF_enc rfl hkF_enc hmM_mem hkM_mem
        ⟨Jet2.enclosesOn_powFromPowers hmF_enc rfl hmP0, hmP0, DInterval.mem_pow hmM_mem n0⟩
        hint2 hk_bound (hm_bound hP hr hD hzeta0 hzeta)
  | none =>
    rw [hsm] at h
    dsimp only at h
    cases hkF : Jet2.kernelModeChecked spec.tL spec.tR .exact with
    | none => rw [hkF] at h; simp at h
    | some kFull =>
      rw [hkF] at h
      dsimp only at h
      injection h with hvals
      subst hvals
      obtain ⟨hk_enc, hk_bound⟩ := Jet2.enclosesOn_kernelModeMajorant hkF
      have huHigh : ∀ n : ℕ,
          (∫ t in Set.Ioc spec.tL.toReal spec.tR.toReal,
            ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n) ≤
            (darbouxSupUpper kFull.v.hi mw.2).toReal := fun n =>
        le_of_darbouxSupUpper hab_le hw_val hw_eq (hint2 n) fun t ht => by
          have hpow1 : ‖marginalCharFun P (c.toReal * t)‖ ^ n ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) (norm_marginalCharFun_le_one P (c.toReal * t))
          exact (mul_le_of_le_one_right (norm_nonneg _) hpow1).trans
            ((hk_bound t ht).trans (hk_enc.mem_v ht).2)
      clear h
      induction ns with
      | nil => exact List.Forall₂.nil
      | cons n rest ih =>
        exact List.Forall₂.cons (huHigh n) ih

private theorem checkLowPanelsWithA0_sound
    {ns : List Nat} {rhoHi hHi zetaLo c eps tau : URat} {jsqI a0I : DInterval}
    {panels : List PrawitzLowPanelSpec} {lowTotals : List (SInt × SInt)}
    (hjsq : jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal))
    (ha0 : a0I.mem fourierProfileA0)
    (h : checkLowPanelsWithA0 ns rhoHi hHi c eps tau jsqI a0I panels = some lowTotals)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hc_pos : 0 < c.toReal)
    (hr : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ rhoHi.toReal + hHi.toReal)
    (hzeta0 : 0 ≤ zetaLo.toReal) (hzeta : zetaLo.toReal ≤ surrogateZeta P) :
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
  obtain ⟨lo, hi, _, _, hlo_eq, hhi_eq, _, _, hinv⟩ :=
    reduceContiguousSegments_sound
      (Inv := Inv)
      (fun p =>
        match evalLowPanelWithA0Checked ns rhoHi hHi c jsqI a0I p with
        | none => none
        | some v => some ⟨p.tL, p.tR, v⟩)
      addLowVec eps tau panels
      (fun p _ seg hseg => by
        cases hev : evalLowPanelWithA0Checked ns rhoHi hHi c jsqI a0I p with
        | none => rw [hev] at hseg; simp at hseg
        | some v =>
          rw [hev] at hseg
          injection hseg with hseg_eq
          subst hseg_eq
          obtain ⟨h1, h2, h3, h4, h5⟩ := evalLowPanelWithA0Checked_sound hjsq ha0 hev
          exact ⟨h1, h2, h3, h4, h5 hP hc_pos hr hD hzeta0 hzeta⟩)
      (fun lo1 hi1 v1 lo2 hi2 v2 v hlo1_pos _ _ _ hle1 hseam hle2 hhi2_le1 hv1 hv2 hadd => by
        have hlo1_pos_r : 0 < lo1.toReal := lo1.toReal_pos_of_pos hlo1_pos
        have hsub01 : Set.Ioc lo1.toReal hi2.toReal ⊆ Set.Ioc 0 1 :=
          fun _ ht => ⟨hlo1_pos_r.trans ht.1, ht.2.trans hhi2_le1⟩
        have hhi1_le2 : hi1.toReal ≤ hi2.toReal := hseam.le.trans hle2
        have hlo2_sub : Set.Ioc lo2.toReal hi2.toReal ⊆ Set.Ioc lo1.toReal hi2.toReal := by
          rw [← hseam]
          exact Set.Ioc_subset_Ioc_left hle1
        have hdisj : Disjoint (Set.Ioc lo1.toReal hi1.toReal) (Set.Ioc lo2.toReal hi2.toReal) := by
          rw [← hseam]
          exact Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
        have hunion :
            Set.Ioc lo1.toReal hi2.toReal =
              Set.Ioc lo1.toReal hi1.toReal ∪ Set.Ioc lo2.toReal hi2.toReal := by
          rw [← hseam]
          exact (Set.Ioc_union_Ioc_eq_Ioc hle1 hhi1_le2).symm
        dsimp [Inv] at hv1 hv2 ⊢
        clear h
        induction hv1 generalizing v2 v with
        | nil =>
          cases hv2 with
          | nil =>
            unfold addLowVec at hadd
            injection hadd with hv_eq
            subst hv_eq
            exact List.Forall₂.nil
        | @cons n p ns' v1' hp _ ih =>
          cases hv2 with
          | @cons _ q _ v2' hq hv2' =>
            unfold addLowVec at hadd
            cases hrest : addLowVec v1' v2' with
            | none => rw [hrest] at hadd; simp at hadd
            | some restOut =>
              rw [hrest] at hadd
              injection hadd with hv_eq
              subst hv_eq
              refine List.Forall₂.cons ?_ (ih _ _ hv2' hrest)
              have hint1 := (hP.integrableOn_prawitzTerm1 n hc_pos ⟨zero_lt_one, le_rfl⟩).mono_set
                hsub01
              have hint3 := (integrableOn_prawitzTerm3 n c.toReal ⟨zero_lt_one, le_rfl⟩).mono_set
                hsub01
              have hs1 :
                  (∫ t in Set.Ioc lo1.toReal hi2.toReal,
                    ‖prawitzKernelK2 t‖ *
                      ‖marginalCharFun P (c.toReal * t) ^ n -
                        (Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤
                    (SInt.add p.1 q.1).toReal := by
                rw [hunion, setIntegral_union hdisj measurableSet_Ioc
                  (hint1.mono_set (Set.Ioc_subset_Ioc_right hhi1_le2))
                  (hint1.mono_set hlo2_sub),
                  SInt.toReal_add]
                exact add_le_add hp.1 hq.1
              have hs3 :
                  (∫ t in Set.Ioc lo1.toReal hi2.toReal,
                    ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
                      Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2)) ≤
                    (SInt.add p.2 q.2).toReal := by
                rw [hunion, setIntegral_union hdisj measurableSet_Ioc
                  (hint3.mono_set (Set.Ioc_subset_Ioc_right hhi1_le2))
                  (hint3.mono_set hlo2_sub),
                  SInt.toReal_add]
                exact add_le_add hp.2 hq.2
              exact ⟨hs1, hs3⟩)
      h
  dsimp [Inv] at hinv
  rwa [hlo_eq, hhi_eq] at hinv

private theorem checkHighPanelsWithA0_sound
    {ns : List Nat} {rhoHi hHi zetaLo c tau finish : URat} {jsqI a0I : DInterval}
    {panels : List PrawitzHighPanelSpec} {highTotals : List SInt}
    (hjsq : jsqI.mem (prawitzCellJsquare rhoHi.toReal zetaLo.toReal))
    (ha0 : a0I.mem fourierProfileA0)
    (h : checkHighPanelsWithA0 ns rhoHi hHi c tau finish jsqI a0I panels = some highTotals)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ rhoHi.toReal + hHi.toReal)
    (hzeta0 : 0 ≤ zetaLo.toReal) (hzeta : zetaLo.toReal ≤ surrogateZeta P) :
    List.Forall₂
      (fun n (uHigh : SInt) =>
        (∫ t in Set.Ioc tau.toReal finish.toReal,
          ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n) ≤ uHigh.toReal)
      ns highTotals := by
  let Inv : URat → URat → List SInt → Prop := fun lo hi vals =>
    List.Forall₂
      (fun n (uHigh : SInt) =>
        (∫ t in Set.Ioc lo.toReal hi.toReal,
          ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n) ≤ uHigh.toReal)
      ns vals
  obtain ⟨lo, hi, _, _, hlo_eq, hhi_eq, _, _, hinv⟩ :=
    reduceContiguousSegments_sound
      (Inv := Inv)
      (fun p =>
        match evalHighPanelWithA0Checked ns rhoHi hHi c jsqI a0I p with
        | none => none
        | some v => some ⟨p.tL, p.tR, v⟩)
      addHighVec tau finish panels
      (fun p _ seg hseg => by
        cases hev : evalHighPanelWithA0Checked ns rhoHi hHi c jsqI a0I p with
        | none => rw [hev] at hseg; simp at hseg
        | some v =>
          rw [hev] at hseg
          injection hseg with hseg_eq
          subst hseg_eq
          obtain ⟨h1, h2, h3, h4, h5⟩ := evalHighPanelWithA0Checked_sound hjsq ha0 hev
          exact ⟨h1, h2, h3, h4, h5 hP hr hD hzeta0 hzeta⟩)
      (fun lo1 hi1 v1 lo2 hi2 v2 v hlo1_pos _ _ _ hle1 hseam hle2 hhi2_le1 hv1 hv2 hadd => by
        have hlo1_pos_r : 0 < lo1.toReal := lo1.toReal_pos_of_pos hlo1_pos
        have hsub : Set.Ioc lo1.toReal hi2.toReal ⊆ Set.Ioc lo1.toReal 1 :=
          Set.Ioc_subset_Ioc_right hhi2_le1
        have hhi1_le2 : hi1.toReal ≤ hi2.toReal := hseam.le.trans hle2
        have hlo2_sub : Set.Ioc lo2.toReal hi2.toReal ⊆ Set.Ioc lo1.toReal hi2.toReal := by
          rw [← hseam]
          exact Set.Ioc_subset_Ioc_left hle1
        have hdisj : Disjoint (Set.Ioc lo1.toReal hi1.toReal) (Set.Ioc lo2.toReal hi2.toReal) := by
          rw [← hseam]
          exact Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
        have hunion :
            Set.Ioc lo1.toReal hi2.toReal =
              Set.Ioc lo1.toReal hi1.toReal ∪ Set.Ioc lo2.toReal hi2.toReal := by
          rw [← hseam]
          exact (Set.Ioc_union_Ioc_eq_Ioc hle1 hhi1_le2).symm
        dsimp [Inv] at hv1 hv2 ⊢
        clear h
        induction hv1 generalizing v2 v with
        | nil =>
          cases hv2 with
          | nil =>
            unfold addHighVec at hadd
            injection hadd with hv_eq
            subst hv_eq
            exact List.Forall₂.nil
        | @cons n u1 ns' v1' hu1 _ ih =>
          cases hv2 with
          | @cons _ u2 _ v2' hu2 hv2' =>
            unfold addHighVec at hadd
            cases hrest : addHighVec v1' v2' with
            | none => rw [hrest] at hadd; simp at hadd
            | some restOut =>
              rw [hrest] at hadd
              injection hadd with hv_eq
              subst hv_eq
              refine List.Forall₂.cons ?_ (ih _ _ hv2' hrest)
              have hint2 :=
                (integrableOn_prawitzTerm2 P n c.toReal
                  ⟨hlo1_pos_r, hle1.trans (hhi1_le2.trans hhi2_le1)⟩).mono_set hsub
              rw [hunion, setIntegral_union hdisj measurableSet_Ioc
                (hint2.mono_set (Set.Ioc_subset_Ioc_right hhi1_le2))
                (hint2.mono_set hlo2_sub),
                SInt.toReal_add]
              exact add_le_add hu1 hu2)
      h
  dsimp [Inv] at hinv
  rwa [hlo_eq, hhi_eq] at hinv

/-! ### 2.4 Cell, Strip, and Cover End-to-End Soundness -/

private theorem zetaLo_le_max_of_checkZetaLoAdmissible
    {rhoHi betaHiLo hLo hHi zetaLo : URat}
    (hr_val : rhoHi.valid = true) (hb_val : betaHiLo.valid = true)
    (hhLo_val : hLo.valid = true) (hhHi_pos : hHi.pos = true)
    (hz_val : zetaLo.valid = true)
    (hok : checkZetaLoAdmissible rhoHi betaHiLo hLo hHi zetaLo = true) :
    zetaLo.toReal ≤
      max hLo.toReal (max (2 / hHi.toReal - rhoHi.toReal) betaHiLo.toReal) := by
  unfold checkZetaLoAdmissible at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with (h1 | h2) | h3
  · exact (URat.toReal_le_of_leVal hz_val hhLo_val h1).trans (le_max_left _ _)
  · exact (URat.toReal_le_of_leVal hz_val hb_val h2).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Nat.ble_eq] at h3
    have hcast :
        ((Nat.mul hHi.num
          (Nat.add (Nat.mul zetaLo.num rhoHi.den) (Nat.mul rhoHi.num zetaLo.den)) : Nat) : ℝ) ≤
        ((Nat.mul 2 (Nat.mul hHi.den (Nat.mul zetaLo.den rhoHi.den)) : Nat) : ℝ) := by
      exact_mod_cast h3
    change ((hHi.num * (zetaLo.num * rhoHi.den + rhoHi.num * zetaLo.den) : Nat) : ℝ) ≤
      ((2 * (hHi.den * (zetaLo.den * rhoHi.den)) : Nat) : ℝ) at hcast
    push_cast at hcast
    have hhHi_r : 0 < hHi.toReal := hHi.toReal_pos_of_pos hhHi_pos
    have hhHi_d : (0 : ℝ) < (hHi.den : ℝ) := by
      have hv := hHi.valid_of_pos hhHi_pos
      unfold URat.valid at hv; rw [Nat.ble_eq] at hv
      exact_mod_cast (by omega : 0 < hHi.den)
    have hz_d : (0 : ℝ) < (zetaLo.den : ℝ) := by
      unfold URat.valid at hz_val; rw [Nat.ble_eq] at hz_val
      exact_mod_cast (by omega : 0 < zetaLo.den)
    have hr_d : (0 : ℝ) < (rhoHi.den : ℝ) := by
      unfold URat.valid at hr_val; rw [Nat.ble_eq] at hr_val
      exact_mod_cast (by omega : 0 < rhoHi.den)
    have hprod_le : hHi.toReal * (zetaLo.toReal + rhoHi.toReal) ≤ 2 := by
      unfold URat.toReal
      have hden_pos : (0 : ℝ) < (hHi.den : ℝ) * ((zetaLo.den : ℝ) * (rhoHi.den : ℝ)) :=
        by positivity
      have hrew :
          ((hHi.num : ℝ) / (hHi.den : ℝ)) *
            ((zetaLo.num : ℝ) / (zetaLo.den : ℝ) + (rhoHi.num : ℝ) / (rhoHi.den : ℝ)) =
          ((hHi.num : ℝ) * ((zetaLo.num : ℝ) * (rhoHi.den : ℝ) +
              (rhoHi.num : ℝ) * (zetaLo.den : ℝ))) /
            ((hHi.den : ℝ) * ((zetaLo.den : ℝ) * (rhoHi.den : ℝ))) := by
        field_simp [hhHi_d.ne', hz_d.ne', hr_d.ne']
      rw [hrew, div_le_iff₀ hden_pos]
      linarith [hcast]
    have hsum_le : zetaLo.toReal + rhoHi.toReal ≤ 2 / hHi.toReal :=
      (le_div_iff₀' hhHi_r).mpr hprod_le
    exact (by linarith : zetaLo.toReal ≤ 2 / hHi.toReal - rhoHi.toReal).trans
      ((le_max_left _ _).trans (le_max_right _ _))

private theorem sq_lt_of_checkScoreSqLt {n : Nat} {totalHi : SInt} {rhoLo target : URat}
    (h : checkScoreSqLt n totalHi rhoLo target = true) :
    (n : ℝ) * (SInt.maxZero totalHi).toReal ^ 2 <
      (target.toReal * rhoLo.toReal) ^ 2 := by
  unfold checkScoreSqLt at h
  cases hg : rhoLo.pos && target.pos with
  | false => rw [hg] at h; simp at h
  | true =>
    rw [hg] at h
    simp only [↓reduceIte] at h
    rw [Bool.and_eq_true] at hg
    rw [Nat.ble_eq] at h
    have hlt_nat :
        Nat.mul n
          (Nat.mul (Nat.mul (SInt.maxZero totalHi).mag (SInt.maxZero totalHi).mag)
            (Nat.mul (Nat.mul target.den target.den) (Nat.mul rhoLo.den rhoLo.den))) <
        Nat.mul
          (Nat.mul (Nat.mul target.num target.num) (Nat.mul rhoLo.num rhoLo.num))
          prawitzGridScaleSq := Nat.lt_of_succ_le h
    have hcast :
        ((Nat.mul n
          (Nat.mul (Nat.mul (SInt.maxZero totalHi).mag (SInt.maxZero totalHi).mag)
            (Nat.mul (Nat.mul target.den target.den) (Nat.mul rhoLo.den rhoLo.den))) : Nat) : ℝ) <
        ((Nat.mul
          (Nat.mul (Nat.mul target.num target.num) (Nat.mul rhoLo.num rhoLo.num))
          prawitzGridScaleSq : Nat) : ℝ) := by
      exact_mod_cast hlt_nat
    unfold prawitzGridScaleSq at hcast
    change ((n * (((SInt.maxZero totalHi).mag * (SInt.maxZero totalHi).mag) *
        ((target.den * target.den) * (rhoLo.den * rhoLo.den))) : Nat) : ℝ) <
      ((((target.num * target.num) * (rhoLo.num * rhoLo.num)) *
        (prawitzGridScale * prawitzGridScale) : Nat) : ℝ) at hcast
    push_cast at hcast
    have ht_d : (0 : ℝ) < (target.den : ℝ) := by
      have hv := target.valid_of_pos hg.2
      unfold URat.valid at hv; rw [Nat.ble_eq] at hv
      exact_mod_cast (by omega : 0 < target.den)
    have hr_d : (0 : ℝ) < (rhoLo.den : ℝ) := by
      have hv := rhoLo.valid_of_pos hg.1
      unfold URat.valid at hv; rw [Nat.ble_eq] at hv
      exact_mod_cast (by omega : 0 < rhoLo.den)
    have hG : (0 : ℝ) < (prawitzGridScale : ℝ) := by
      unfold prawitzGridScale; norm_num
    have hmax_eq : (SInt.maxZero totalHi).toReal =
        ((SInt.maxZero totalHi).mag : ℝ) / (prawitzGridScale : ℝ) := by
      cases totalHi with
      | mk neg mag => cases neg <;> simp [SInt.maxZero, SInt.toReal, SInt.toInt, SInt.zero]
    rw [hmax_eq]
    unfold URat.toReal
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

private theorem exists_of_checkCellTotalsForNs
    {rhoLo rhoHi c tau eps target : URat} {endN endH : SInt}
    {ns : List Nat} {lowTotals : List (SInt × SInt)} {highTotals : List SInt}
    {P1 : Nat → SInt × SInt → Prop} {P2 : Nat → SInt → Prop}
    (hlow : List.Forall₂ P1 ns lowTotals)
    (hhigh : List.Forall₂ P2 ns highTotals)
    (hchk : checkCellTotalsForNs rhoLo rhoHi c tau eps target endN endH
      ns lowTotals highTotals = true)
    {n : Nat} (hn : n ∈ ns) :
    ∃ lowPair highSum,
      P1 n lowPair ∧ P2 n highSum ∧
      (match endpointLUpperChecked n rhoHi c eps,
          sharpenedTailUpperChecked n c tau with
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
        unfold checkCellTotalsForNs at hchk
        rw [Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hn with rfl | hmem
        · exact ⟨_, _, hmLow, hmHigh, hchk.1⟩
        · exact ih hlowRest hhighRest hchk.2 hmem

/-- **Unconditional single-cell score soundness (`checkHCellSpec`):**
for any `StandardizedLaw P` with `thirdAbsoluteMoment P ∈ [rhoLo, rhoHi]` and
`max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ [cell.hLo, cell.hHi]`,
`checkHCellSpec ns rhoLo rhoHi betaHiLo eps target cell = true` entails
`normalizedScore P n < target.toReal` for every `n ∈ ns`. -/
theorem StandardizedLaw.normalizedScore_lt_of_checkHCellSpec
    {ns : List Nat} {rhoLo rhoHi betaHiLo eps target : URat} {cell : PrawitzHCellSpec}
    (hvalid : checkHCellSpec ns rhoLo rhoHi betaHiLo eps target cell = true)
    {n : ℕ} (hn : n ∈ ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈
      Set.Icc cell.hLo.toReal cell.hHi.toReal) :
    normalizedScore P n < target.toReal := by
  unfold checkHCellSpec at hvalid
  simp only [Bool.and_eq_true, and_assoc] at hvalid
  rcases hvalid with
    ⟨hns_ne, hns_pos, hrLo_val, hrHi_val, hb_val, heps_pos, htgt_pos, heps_lt1,
      hrLo_ge1, _, hbeta_quad, hhLo_pos, hhHi_val, hh_le, _, hz_val, _,
      hzeta_adm, hc_pos, htau_pos, htau_lt1, heps_tau, hlow_v, hhigh_v, htau_ose, hmatch⟩
  have hn_ble : Nat.ble 1 n = true := (allBoolList_iff _ ns).mp hns_pos n hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_ble_eq_true hn_ble)
  clear hns_ne hns_pos hlow_v hhigh_v
  have hrLo_ge1_r : 1 ≤ rhoLo.toReal := by
    have h1 := URat.toReal_le_of_leVal (by decide) hrLo_val hrLo_ge1
    simpa [URat.toReal] using h1
  have hrLo_pos : 0 < rhoLo.toReal := by linarith
  have htgt_pos_r : 0 < target.toReal := target.toReal_pos_of_pos htgt_pos
  have hc_pos_r : 0 < cell.c.toReal := cell.c.toReal_pos_of_pos hc_pos
  have htau_pos_r : 0 < cell.tau.toReal := cell.tau.toReal_pos_of_pos htau_pos
  have htau_lt1_r : cell.tau.toReal < 1 := by
    have h1 := cell.tau.toReal_lt_of_ltVal (cell.tau.valid_of_pos htau_pos) (by decide) htau_lt1
    simpa [URat.toReal] using h1
  have htau_Ioc : cell.tau.toReal ∈ Set.Ioc 0 1 := ⟨htau_pos_r, htau_lt1_r.le⟩
  have heps_val : eps.valid = true := eps.valid_of_pos heps_pos
  have heps_nn : 0 ≤ eps.toReal := eps.toReal_nonneg
  have heps_le_tau : eps.toReal ≤ cell.tau.toReal :=
    URat.toReal_le_of_leVal heps_val (cell.tau.valid_of_pos htau_pos) heps_tau
  let oneSubEps : URat := ⟨Nat.sub eps.den eps.num, eps.den⟩
  have hose_val : oneSubEps.valid = true := heps_val
  have heps_num_lt : eps.num < eps.den := by
    unfold URat.ltVal at heps_lt1; rw [Nat.ble_eq] at heps_lt1
    change eps.num * 1 + 1 ≤ 1 * eps.den at heps_lt1
    omega
  have hose_eq : oneSubEps.toReal = 1 - eps.toReal := by
    dsimp [oneSubEps, URat.toReal]
    have hed : (0 : ℝ) < (eps.den : ℝ) := by
      unfold URat.valid at heps_val; rw [Nat.ble_eq] at heps_val
      exact_mod_cast (by omega : 0 < eps.den)
    change ((eps.den - eps.num : Nat) : ℝ) / (eps.den : ℝ) = _
    rw [Nat.cast_sub heps_num_lt.le]
    field_simp [hed.ne']
  have htau_le_ose : cell.tau.toReal ≤ 1 - eps.toReal := by
    rw [← hose_eq]
    exact URat.toReal_le_of_leVal (cell.tau.valid_of_pos htau_pos) hose_val htau_ose
  have hhLo_val : cell.hLo.valid = true := cell.hLo.valid_of_pos hhLo_pos
  have hhHi_pos : cell.hHi.pos = true := by
    unfold URat.pos at hhLo_pos ⊢
    unfold URat.leVal at hh_le
    unfold URat.valid at hhHi_val
    simp only [Bool.and_eq_true, Nat.ble_eq] at hhLo_pos hh_le hhHi_val ⊢
    have hpos : 0 < cell.hLo.num * cell.hHi.den := Nat.mul_pos hhLo_pos.1 hhHi_val
    have hlt : 0 < cell.hHi.num * cell.hLo.den := Nat.lt_of_lt_of_le hpos hh_le
    exact ⟨Nat.pos_of_mul_pos_right hlt, hhHi_val⟩
  have hbeta_surr : betaHiLo.toReal ≤ surrogateB rhoHi.toReal := by
    unfold checkBetaHiLoQuad at hbeta_quad
    simp only [Bool.and_eq_true] at hbeta_quad
    exact URat.toReal_le_surrogateB_of_quad hrHi_val hb_val hbeta_quad.2
  have hzeta_max := zetaLo_le_max_of_checkZetaLoAdmissible
    hrHi_val hb_val hhLo_val hhHi_pos hz_val hzeta_adm
  have hzeta_surr : cell.zetaLo.toReal ≤ surrogateZeta P :=
    hP.zetaLo_le_surrogateZeta_of_cell hρ hH hbeta_surr hzeta_max
  have hD_ceil : thirdAbsoluteMoment P + surrogateEta P ≤ rhoHi.toReal + cell.hHi.toReal :=
    hP.surrogateEta_add_le_of_Hstar_mem hρ hH
  cases hjsq : cellJsquareDI rhoHi cell.zetaLo with
  | none => rw [hjsq] at hmatch; simp at hmatch
  | some jsqI =>
    cases ha0 : DInterval.profileA0Checked with
    | none => rw [hjsq, ha0] at hmatch; simp at hmatch
    | some a0I =>
      cases hendN : endpointNUpperChecked eps with
      | none => rw [hjsq, ha0, hendN] at hmatch; simp at hmatch
      | some endN =>
        cases hendH : endpointHUpperChecked eps with
        | none => rw [hjsq, ha0, hendN, hendH] at hmatch; simp at hmatch
        | some endH =>
          rw [hjsq, ha0, hendN, hendH] at hmatch
          dsimp only at hmatch
          cases hlow : checkLowPanelsWithA0 ns rhoHi cell.hHi cell.c eps cell.tau
              jsqI a0I cell.lowPanels with
          | none => rw [hlow] at hmatch; simp at hmatch
          | some lowTotals =>
            cases hhigh : checkHighPanelsWithA0 ns rhoHi cell.hHi cell.c cell.tau oneSubEps
                jsqI a0I cell.highPanels with
            | none => rw [hlow, hhigh] at hmatch; simp at hmatch
            | some highTotals =>
              rw [hlow, hhigh] at hmatch
              dsimp only at hmatch
              obtain ⟨hjsq_mem, _, _⟩ := mem_cellJsquareDI hjsq
              obtain ⟨ha0_mem, _, _⟩ := DInterval.mem_profileA0Checked ha0
              obtain ⟨hendN_le, hpi_eps⟩ := le_of_endpointNUpperChecked hendN
              obtain ⟨hendH_le, _⟩ := le_of_endpointHUpperChecked hendH
              have hlow_f2 := checkLowPanelsWithA0_sound hjsq_mem ha0_mem hlow
                hP hc_pos_r hρ.2 hD_ceil cell.zetaLo.toReal_nonneg hzeta_surr
              have hhigh_f2 := checkHighPanelsWithA0_sound hjsq_mem ha0_mem hhigh
                hP hρ.2 hD_ceil cell.zetaLo.toReal_nonneg hzeta_surr
              rw [hose_eq] at hhigh_f2
              obtain ⟨lowPair, highSum, hmLow, hmHigh, hcur⟩ :=
                exists_of_checkCellTotalsForNs hlow_f2 hhigh_f2 hmatch hn
              cases hendL : endpointLUpperChecked n rhoHi cell.c eps with
              | none => rw [hendL] at hcur; cases hcur
              | some endL =>
                cases htail : sharpenedTailUpperChecked n cell.c cell.tau with
                | none => rw [hendL, htail] at hcur; cases hcur
                | some tailHi =>
                  rw [hendL, htail] at hcur
                  let baseS :=
                    SInt.add
                      (SInt.add
                        (SInt.add
                          (SInt.add (SInt.add lowPair.1 endL) lowPair.2)
                          endN)
                        highSum)
                      endH
                  let totalHi := SInt.add baseS tailHi
                  change (totalHi.letForce fun tHi =>
                    checkScoreSqLt n tHi rhoLo target) = true at hcur
                  rw [sint_letForce_eq] at hcur
                  obtain ⟨hendL_le, _⟩ := le_of_endpointLUpperChecked hendL
                  obtain ⟨htail_le, _⟩ := le_of_sharpenedTailUpperChecked htail
                  have htot_le :
                      prawitzEndpointSplitBound P n rhoHi.toReal cell.c.toReal
                        cell.tau.toReal eps.toReal eps.toReal ≤
                        (SInt.maxZero totalHi).toReal := by
                    have h1 :
                        prawitzEndpointSplitBound P n rhoHi.toReal cell.c.toReal
                          cell.tau.toReal eps.toReal eps.toReal ≤
                          totalHi.toReal := by
                      unfold prawitzEndpointSplitBound
                      dsimp only [totalHi, baseS]
                      repeat rw [SInt.toReal_add]
                      linarith [hmLow.1, hmLow.2, hmHigh, hendL_le, hendN_le,
                        hendH_le, htail_le]
                    rw [SInt.toReal_maxZero]
                    exact h1.trans (le_max_right 0 _)
                  have hsq_lt := sq_lt_of_checkScoreSqLt hcur
                  exact hP.normalizedScore_lt_of_endpointSplit_sq_lt
                    hn_pos hrLo_pos hρ.1 hρ.2 hc_pos_r htau_Ioc
                    heps_nn heps_le_tau hpi_eps heps_nn htau_le_ose hpi_eps
                    htot_le htgt_pos_r hsq_lt

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_lt_of_checkHCellSpec`. -/
theorem normalizedScore_lt_of_checkHCellSpec
    {ns : List Nat} {rhoLo rhoHi betaHiLo eps target : URat} {cell : PrawitzHCellSpec}
    (hvalid : checkHCellSpec ns rhoLo rhoHi betaHiLo eps target cell = true)
    {n : ℕ} (hn : n ∈ ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈
      Set.Icc cell.hLo.toReal cell.hHi.toReal) :
    normalizedScore P n < target.toReal :=
  hP.normalizedScore_lt_of_checkHCellSpec hvalid hn hρ hH

/-- **Unconditional `ρ`-strip score soundness (`checkRhoStripSpec`):**
for any `StandardizedLaw P` with `thirdAbsoluteMoment P ∈ [strip.rhoLo, strip.rhoHi]`,
`checkRhoStripSpec ns eps target strip = true` entails
`normalizedScore P n < target.toReal` for every `n ∈ ns` (with zero bounded-support,
higher-moment, or no-zero-atom assumptions). -/
theorem StandardizedLaw.normalizedScore_lt_of_checkRhoStripSpec
    {ns : List Nat} {eps target : URat} {strip : PrawitzRhoStripSpec}
    (hvalid : checkRhoStripSpec ns eps target strip = true)
    {n : ℕ} (hn : n ∈ ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc strip.rhoLo.toReal strip.rhoHi.toReal) :
    normalizedScore P n < target.toReal := by
  unfold checkRhoStripSpec checkRhoStripHeader at hvalid
  simp only [Bool.and_eq_true, and_assoc] at hvalid
  rcases hvalid with
    ⟨_, _, _, _, _, hrHi_val, hb_val, _, _, hbeta_quad, hcov, hcells⟩
  have hbeta_surr : strip.betaHiLo.toReal ≤ surrogateB strip.rhoHi.toReal := by
    unfold checkBetaHiLoQuad at hbeta_quad
    simp only [Bool.and_eq_true] at hbeta_quad
    exact URat.toReal_le_surrogateB_of_quad hrHi_val hb_val hbeta_quad.2
  have hH_strip :
      max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈
        Set.Icc strip.betaHiLo.toReal (⟨1, 1⟩ : URat).toReal := by
    have hH1 := hP.Hstar_mem_Icc_surrogateB_one hρ hbeta_surr
    simpa [URat.toReal] using hH1
  obtain ⟨cell, hcell_mem, _, _, hH_cell⟩ :=
    mem_some_of_checkContiguousURatCover
      PrawitzHCellSpec.hLo PrawitzHCellSpec.hHi hb_val (by decide) hcov hH_strip
  have hcell_ok := (allBoolList_iff _ strip.cells).mp hcells cell hcell_mem
  exact hP.normalizedScore_lt_of_checkHCellSpec hcell_ok hn hρ hH_cell

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_lt_of_checkRhoStripSpec`. -/
theorem normalizedScore_lt_of_checkRhoStripSpec
    {ns : List Nat} {eps target : URat} {strip : PrawitzRhoStripSpec}
    (hvalid : checkRhoStripSpec ns eps target strip = true)
    {n : ℕ} (hn : n ∈ ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc strip.rhoLo.toReal strip.rhoHi.toReal) :
    normalizedScore P n < target.toReal :=
  hP.normalizedScore_lt_of_checkRhoStripSpec hvalid hn hρ

/-- **Unconditional multi-strip cover score soundness (`checkCoverSpec`):**
for any `StandardizedLaw P` with `thirdAbsoluteMoment P ∈ [cover.rhoStart, cover.rhoEnd]`,
`checkCoverSpec cover = true` entails `normalizedScore P n < cover.target.toReal`
for every `n ∈ cover.ns`. -/
theorem StandardizedLaw.normalizedScore_lt_of_checkCoverSpec
    {cover : PrawitzCoverSpec} (hvalid : checkCoverSpec cover = true)
    {n : ℕ} (hn : n ∈ cover.ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc cover.rhoStart.toReal cover.rhoEnd.toReal) :
    normalizedScore P n < cover.target.toReal := by
  unfold checkCoverSpec checkCoverHeader at hvalid
  simp only [Bool.and_eq_true, and_assoc] at hvalid
  rcases hvalid with
    ⟨_, _, hstart_val, hend_val, _, _, _, _, hcov, hstrips⟩
  obtain ⟨strip, hstrip_mem, _, _, hρ_strip⟩ :=
    mem_some_of_checkContiguousURatCover
      PrawitzRhoStripSpec.rhoLo PrawitzRhoStripSpec.rhoHi
      hstart_val hend_val hcov hρ
  have hstrip_ok := (allBoolList_iff _ cover.strips).mp hstrips strip hstrip_mem
  exact hP.normalizedScore_lt_of_checkRhoStripSpec hstrip_ok hn hρ_strip

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_lt_of_checkCoverSpec`. -/
theorem normalizedScore_lt_of_checkCoverSpec
    {cover : PrawitzCoverSpec} (hvalid : checkCoverSpec cover = true)
    {n : ℕ} (hn : n ∈ cover.ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc cover.rhoStart.toReal cover.rhoEnd.toReal) :
    normalizedScore P n < cover.target.toReal :=
  hP.normalizedScore_lt_of_checkCoverSpec hvalid hn hρ

private def HeadListRel {α : Type} (xs ys : List α) : Prop :=
  ∃ a rest, xs = a :: rest ∧ ys = [a]

private def SegHeadRel {α : Type} (s1 s2 : PanelSeg (List α)) : Prop :=
  s1.lo = s2.lo ∧ s1.hi = s2.hi ∧ HeadListRel s1.val s2.val

private def OptDom {α : Type} (R : α → α → Prop) (o1 o2 : Option α) : Prop :=
  ∀ v1, o1 = some v1 → ∃ v2, o2 = some v2 ∧ R v1 v2

private def PendDom {α : Type} (R : α → α → Prop)
    (p1 p2 : Option (Option α)) : Prop :=
  match p1, p2 with
  | none, none => True
  | some o1, some o2 => OptDom R o1 o2
  | _, _ => False

private theorem pairReduceAux_dom {α : Type} {R : α → α → Prop}
    (comb : α → α → Option α)
    (hcomb : ∀ a1 b1 c1 a2 b2, R a1 a2 → R b1 b2 → comb a1 b1 = some c1 →
      ∃ c2, comb a2 b2 = some c2 ∧ R c1 c2)
    {p1 p2 : Option (Option α)} {xs1 xs2 : List (Option α)}
    (hp : PendDom R p1 p2) (hxs : List.Forall₂ (OptDom R) xs1 xs2) :
    List.Forall₂ (OptDom R) (pairReduceAux comb p1 xs1) (pairReduceAux comb p2 xs2) := by
  induction hxs generalizing p1 p2 with
  | nil =>
    cases p1 <;> cases p2
    · exact List.Forall₂.nil
    · cases hp
    · cases hp
    · exact List.Forall₂.cons hp List.Forall₂.nil
  | @cons oy1 oy2 rest1 rest2 hoy hrest ih =>
    cases p1 <;> cases p2
    · exact ih hoy
    · cases hp
    · cases hp
    · rename_i ox1 ox2
      refine List.Forall₂.cons ?_ (ih (p1 := none) (p2 := none) trivial)
      intro v1 hv1
      cases h1 : ox1 with
      | none => simp [h1] at hv1
      | some vx1 =>
        cases h2 : oy1 with
        | none => simp [h1, h2] at hv1
        | some vy1 =>
          simp only [h1, h2] at hv1
          obtain ⟨vx2, hvx2, hr1⟩ := hp vx1 h1
          obtain ⟨vy2, hvy2, hr2⟩ := hoy vy1 h2
          obtain ⟨v2, hv2, hr3⟩ := hcomb vx1 vy1 v1 vx2 vy2 hr1 hr2 hv1
          refine ⟨v2, ?_, hr3⟩
          simp [hvx2, hvy2, hv2]

private theorem treeReduceAux_dom {α : Type} {R : α → α → Prop}
    (comb : α → α → Option α)
    (hcomb : ∀ a1 b1 c1 a2 b2, R a1 a2 → R b1 b2 → comb a1 b1 = some c1 →
      ∃ c2, comb a2 b2 = some c2 ∧ R c1 c2)
    (fuel : Nat) {xs1 xs2 : List (Option α)}
    (hxs : List.Forall₂ (OptDom R) xs1 xs2)
    {out1 : α} (hout1 : treeReduceAux comb fuel xs1 = some out1) :
    ∃ out2, treeReduceAux comb fuel xs2 = some out2 ∧ R out1 out2 := by
  induction fuel generalizing xs1 xs2 with
  | zero => simp [treeReduceAux] at hout1
  | succ fuel' ih =>
    unfold treeReduceAux at hout1 ⊢
    cases hxs with
    | nil => simp at hout1
    | cons hoy hrest =>
      cases hrest with
      | nil => exact hoy out1 hout1
      | cons hoy2 hrest2 =>
        exact ih (pairReduceAux_dom comb hcomb (p1 := none) (p2 := none) trivial
          (List.Forall₂.cons hoy (List.Forall₂.cons hoy2 hrest2))) hout1

private theorem mapLeafOption_dom {α β : Type} {R : β → β → Prop}
    (f1 f2 : α → Option β) (hf : ∀ x, OptDom R (f1 x) (f2 x)) (xs : List α) :
    List.Forall₂ (OptDom R) (mapLeafOption f1 xs) (mapLeafOption f2 xs) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x rest ih => exact List.Forall₂.cons (hf x) ih

private theorem combPanelSeg_segHeadRel {α : Type}
    (comb : List α → List α → Option (List α))
    (hcomb : ∀ a1 b1 c1 a2 b2, HeadListRel a1 a2 → HeadListRel b1 b2 →
      comb a1 b1 = some c1 → ∃ c2, comb a2 b2 = some c2 ∧ HeadListRel c1 c2)
    {s1 t1 u1 s2 t2 : PanelSeg (List α)}
    (hs : SegHeadRel s1 s2) (ht : SegHeadRel t1 t2)
    (hu : combPanelSeg comb s1 t1 = some u1) :
    ∃ u2, combPanelSeg comb s2 t2 = some u2 ∧ SegHeadRel u1 u2 := by
  rcases hs with ⟨hlo1, hhi1, hva⟩
  rcases ht with ⟨hlo2, hhi2, hvb⟩
  unfold combPanelSeg at hu ⊢
  rw [← hhi1, ← hlo2]
  obtain ⟨heq, hu⟩ := option_ite_bind_some hu
  rw [heq]; simp only [↓reduceIte]
  cases hc1 : comb s1.val t1.val with
  | none => rw [hc1] at hu; simp at hu
  | some c1 =>
    rw [hc1] at hu
    injection hu with hu_eq
    subst hu_eq
    obtain ⟨c2, hc2, hvc⟩ := hcomb s1.val t1.val c1 s2.val t2.val hva hvb hc1
    rw [hc2]
    exact ⟨⟨s2.lo, t2.hi, c2⟩, rfl, hlo1, hhi2, hvc⟩

private theorem reduceContiguousSegments_segHeadRel {α β : Type}
    (f1 f2 : α → Option (PanelSeg (List β)))
    (comb : List β → List β → Option (List β))
    (hf : ∀ x, OptDom SegHeadRel (f1 x) (f2 x))
    (hcomb : ∀ a1 b1 c1 a2 b2, HeadListRel a1 a2 → HeadListRel b1 b2 →
      comb a1 b1 = some c1 → ∃ c2, comb a2 b2 = some c2 ∧ HeadListRel c1 c2)
    (start finish : URat) (xs : List α) {out1 : List β}
    (hout1 : reduceContiguousSegments f1 comb start finish xs = some out1) :
    ∃ out2, reduceContiguousSegments f2 comb start finish xs = some out2 ∧
      HeadListRel out1 out2 := by
  unfold reduceContiguousSegments at hout1 ⊢
  obtain ⟨hv, hout1⟩ := option_ite_bind_some hout1
  rw [hv]; simp only [↓reduceIte]
  cases ht1 : treeReduceAux (combPanelSeg comb) 20 (mapLeafOption f1 xs) with
  | none => rw [ht1] at hout1; simp at hout1
  | some seg1 =>
    rw [ht1] at hout1
    dsimp only at hout1
    obtain ⟨hend, rfl⟩ := option_ite_some hout1
    obtain ⟨seg2, ht2, hlo, hhi, hrel⟩ :=
      treeReduceAux_dom (combPanelSeg comb)
        (fun _ _ _ _ _ => combPanelSeg_segHeadRel comb hcomb)
        20 (mapLeafOption_dom f1 f2 hf xs) ht1
    rw [ht2]
    dsimp only
    rw [← hlo, ← hhi, hend]; simp only [↓reduceIte]
    exact ⟨seg2.val, rfl, hrel⟩

private theorem addLowVec_headListRel {a1 b1 c1 a2 b2 : List (SInt × SInt)}
    (ha : HeadListRel a1 a2) (hb : HeadListRel b1 b2)
    (hc : addLowVec a1 b1 = some c1) :
    ∃ c2, addLowVec a2 b2 = some c2 ∧ HeadListRel c1 c2 := by
  rcases ha with ⟨pa, ra, rfl, rfl⟩
  rcases hb with ⟨pb, rb, rfl, rfl⟩
  unfold addLowVec at hc
  cases hrest : addLowVec ra rb with
  | none => rw [hrest] at hc; simp at hc
  | some rc =>
    rw [hrest] at hc
    injection hc with hc_eq
    subst hc_eq
    exact ⟨[(SInt.add pa.1 pb.1, SInt.add pa.2 pb.2)], rfl, _, rc, rfl, rfl⟩

private theorem addHighVec_headListRel {a1 b1 c1 a2 b2 : List SInt}
    (ha : HeadListRel a1 a2) (hb : HeadListRel b1 b2)
    (hc : addHighVec a1 b1 = some c1) :
    ∃ c2, addHighVec a2 b2 = some c2 ∧ HeadListRel c1 c2 := by
  rcases ha with ⟨sa, ra, rfl, rfl⟩
  rcases hb with ⟨sb, rb, rfl, rfl⟩
  unfold addHighVec at hc
  cases hrest : addHighVec ra rb with
  | none => rw [hrest] at hc; simp at hc
  | some rc =>
    rw [hrest] at hc
    injection hc with hc_eq
    subst hc_eq
    exact ⟨[SInt.add sa sb], rfl, _, rc, rfl, rfl⟩

private theorem evalLowPanelWithA0Checked_cons_dom (n0 : Nat) (rest : List Nat)
    (rhoHi hHi c : URat) (jsqI a0I : DInterval) (p : PrawitzLowPanelSpec) :
    OptDom SegHeadRel
      (lowPanelLeaf (n0 :: rest) rhoHi hHi c jsqI a0I p)
      (lowPanelLeaf [n0] rhoHi hHi c jsqI a0I p) := by
  intro seg1 hseg1
  unfold lowPanelLeaf at hseg1 ⊢
  cases he1 : evalLowPanelWithA0Checked (n0 :: rest) rhoHi hHi c jsqI a0I p with
  | none => rw [he1] at hseg1; simp at hseg1
  | some v1 =>
    rw [he1] at hseg1
    injection hseg1 with hseg1_eq
    subst hseg1_eq
    unfold evalLowPanelWithA0Checked at he1 ⊢
    dsimp only at he1 ⊢
    obtain ⟨hg, he1⟩ := option_ite_bind_some he1
    rw [hg]; simp only [↓reduceIte]
    cases hsm : p.smooth with
    | some sm =>
      rcases sm with ⟨mm, km, es⟩
      rw [hsm] at he1
      dsimp only at he1 ⊢
      split at he1; swap; · cases he1
      split at he1
      · rename_i hskip
        rw [hskip]; simp only [↓reduceIte]
        injection he1 with hv1
        subst hv1
        exact ⟨_, rfl, rfl, rfl, _, _, rfl, rfl⟩
      · rename_i hskip
        rw [Bool.eq_false_iff.mpr hskip]; simp only [Bool.false_eq_true, ↓reduceIte]
        injection he1 with hv1
        subst hv1
        exact ⟨_, rfl, rfl, rfl, _, _, rfl, rfl⟩
    | none =>
      rw [hsm] at he1
      dsimp only at he1 ⊢
      split at he1; swap; · cases he1
      injection he1 with hv1
      subst hv1
      exact ⟨_, rfl, rfl, rfl, _, _, rfl, rfl⟩

private theorem evalHighPanelWithA0Checked_cons_dom (n0 : Nat) (rest : List Nat)
    (rhoHi hHi c : URat) (jsqI a0I : DInterval) (p : PrawitzHighPanelSpec) :
    OptDom SegHeadRel
      (highPanelLeaf (n0 :: rest) rhoHi hHi c jsqI a0I p)
      (highPanelLeaf [n0] rhoHi hHi c jsqI a0I p) := by
  intro seg1 hseg1
  unfold highPanelLeaf at hseg1 ⊢
  cases he1 : evalHighPanelWithA0Checked (n0 :: rest) rhoHi hHi c jsqI a0I p with
  | none => rw [he1] at hseg1; simp at hseg1
  | some v1 =>
    rw [he1] at hseg1
    injection hseg1 with hseg1_eq
    subst hseg1_eq
    unfold evalHighPanelWithA0Checked at he1 ⊢
    dsimp only at he1 ⊢
    obtain ⟨hg, he1⟩ := option_ite_bind_some he1
    rw [hg]; simp only [↓reduceIte]
    cases hsm : p.smooth with
    | some sm =>
      rcases sm with ⟨mm, km⟩
      rw [hsm] at he1
      dsimp only at he1 ⊢
      split at he1; swap; · cases he1
      injection he1 with hv1
      subst hv1
      exact ⟨_, rfl, rfl, rfl, _, _, rfl, rfl⟩
    | none =>
      rw [hsm] at he1
      dsimp only at he1 ⊢
      split at he1; · cases he1
      injection he1 with hv1
      subst hv1
      exact ⟨_, rfl, rfl, rfl, _, _, rfl, rfl⟩

/-- Projects a multi-index cell certificate `checkHCellSpec (n0 :: rest) ... = true`
onto its head index `[n0]` in zero quadrature recomputation time, since `n0` is
evaluated identically as the head element across every panel, segment merge, and
score check. -/
theorem checkHCellSpec_of_cons {n0 : Nat} {rest : List Nat}
    {rhoLo rhoHi betaHiLo eps target : URat} {cell : PrawitzHCellSpec}
    (h : checkHCellSpec (n0 :: rest) rhoLo rhoHi betaHiLo eps target cell = true) :
    checkHCellSpec [n0] rhoLo rhoHi betaHiLo eps target cell = true := by
  unfold checkHCellSpec at h ⊢
  simp only [Bool.and_eq_true, and_assoc] at h ⊢
  rcases h with
    ⟨_, hall_ns, hrlo, hrhi, hbhi, heps, htgt, heps1, hrlo1, hrlohi, hbquad,
      hhlo, hhhi, hhlohi, hhhi1, hzlo, hzlor, hzad, hcpos, htaupos, htau1,
      hepstau, hlowv, hhighv, htauose, hmatch⟩
  have hn0_ge1 : allBoolList (fun n => Nat.ble 1 n) [n0] = true := by
    simp only [allBoolList, Bool.and_eq_true] at hall_ns ⊢
    exact ⟨hall_ns.1, trivial⟩
  refine ⟨rfl, hn0_ge1, hrlo, hrhi, hbhi, heps, htgt, heps1, hrlo1, hrlohi, hbquad,
    hhlo, hhhi, hhlohi, hhhi1, hzlo, hzlor, hzad, hcpos, htaupos, htau1,
    hepstau, hlowv, hhighv, htauose, ?_⟩
  split at hmatch; swap; · cases hmatch
  rename_i jsqI a0I endN endH hjsq ha0 hendN hendH
  cases hlow1 : checkLowPanelsWithA0 (n0 :: rest) rhoHi cell.hHi cell.c eps cell.tau jsqI a0I cell.lowPanels with
  | none => rw [hlow1] at hmatch; simp at hmatch
  | some lowTotals1 =>
    cases hhigh1 : checkHighPanelsWithA0 (n0 :: rest) rhoHi cell.hHi cell.c cell.tau
        ⟨Nat.sub eps.den eps.num, eps.den⟩ jsqI a0I cell.highPanels with
    | none => rw [hlow1, hhigh1] at hmatch; simp at hmatch
    | some highTotals1 =>
      rw [hlow1, hhigh1] at hmatch
      dsimp only at hmatch
      obtain ⟨lowTotals2, hlow2, hrelL⟩ :=
        reduceContiguousSegments_segHeadRel
          (lowPanelLeaf (n0 :: rest) rhoHi cell.hHi cell.c jsqI a0I)
          (lowPanelLeaf [n0] rhoHi cell.hHi cell.c jsqI a0I)
          addLowVec
          (evalLowPanelWithA0Checked_cons_dom n0 rest rhoHi cell.hHi cell.c jsqI a0I)
          (fun _ _ _ _ _ => addLowVec_headListRel)
          eps cell.tau cell.lowPanels hlow1
      obtain ⟨highTotals2, hhigh2, hrelH⟩ :=
        reduceContiguousSegments_segHeadRel
          (highPanelLeaf (n0 :: rest) rhoHi cell.hHi cell.c jsqI a0I)
          (highPanelLeaf [n0] rhoHi cell.hHi cell.c jsqI a0I)
          addHighVec
          (evalHighPanelWithA0Checked_cons_dom n0 rest rhoHi cell.hHi cell.c jsqI a0I)
          (fun _ _ _ _ _ => addHighVec_headListRel)
          cell.tau ⟨Nat.sub eps.den eps.num, eps.den⟩ cell.highPanels hhigh1
      change checkLowPanelsWithA0 [n0] rhoHi cell.hHi cell.c eps cell.tau jsqI a0I cell.lowPanels =
        some lowTotals2 at hlow2
      change checkHighPanelsWithA0 [n0] rhoHi cell.hHi cell.c cell.tau
        ⟨Nat.sub eps.den eps.num, eps.den⟩ jsqI a0I cell.highPanels =
        some highTotals2 at hhigh2
      rw [hlow2, hhigh2]
      dsimp only
      rcases hrelL with ⟨lp, lrest, rfl, rfl⟩
      rcases hrelH with ⟨hs, hrest, rfl, rfl⟩
      unfold checkCellTotalsForNs at hmatch ⊢
      rw [Bool.and_eq_true] at hmatch
      rw [Bool.and_eq_true]
      exact ⟨hmatch.1, rfl⟩

end

end BerryEsseen
