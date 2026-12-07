module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Shared Certificate Data Structures for Finite Fourier Prawitz Exclusions

This module freezes the compact finite certificate types, exact unsigned rational
endpoints (`URat`), fixed-point `2^60`-scaled outward intervals (`SInt`,
`DInterval`), whole-panel second-order Taylor jet semantics (`Jet2.EnclosesOn`),
smooth branch tags (`SqChoiceMode`, `ModulusMode`, `KernelMode`,
`PrawitzLowPanelSpec`, `PrawitzHighPanelSpec`), parameter-cell and strip cover
records (`PrawitzHCellSpec`, `PrawitzRhoStripSpec`, `PrawitzCoverSpec`), and the
authentic six-cell `n = 20` pilot substrip contract on `ρ ∈ [6/5, 601/500]` from
`UNCONDITIONAL_SURROGATE_H_PLAN_V1`.

All executable boolean checkers and their real soundness proofs live in
`FourierIntervalBounds.lean`, `PrawitzCellMajorants.lean`, and
`PrawitzQuadrature.lean`.
-/

@[expose] public section

namespace BerryEsseen

/-! ## 1. Fixed-point scale `2^60` and unsigned rational endpoints (`URat`) -/

/-- Binary exponent `60` for outward fixed-point interval arithmetic. -/
def prawitzGridShift : Nat := 60

/-- Outward fixed-point grid denominator `G = 2^60 = 1152921504606846976`. -/
def prawitzGridScale : Nat := 1152921504606846976

theorem prawitzGridScale_eq : prawitzGridScale = 2 ^ 60 := rfl

theorem prawitzGridScale_pos_nat : 0 < prawitzGridScale := by
  decide

theorem prawitzGridScale_pos : (0 : ℝ) < (prawitzGridScale : ℝ) := by
  exact_mod_cast prawitzGridScale_pos_nat

/-- Exact nonnegative rational `num / den` stored without GCD normalization so
kernel comparisons reduce directly via GMP `Nat` primitives. -/
structure URat where
  num : Nat
  den : Nat
deriving Repr, DecidableEq

/-- Denominator positivity guard `1 ≤ q.den`. -/
@[inline] def URat.valid (q : URat) : Bool :=
  Nat.ble 1 q.den

/-- Strict positivity guard `1 ≤ q.num ∧ 1 ≤ q.den`. -/
@[inline] def URat.pos (q : URat) : Bool :=
  Nat.ble 1 q.num && Nat.ble 1 q.den

/-- Real value `(q.num : ℝ) / (q.den : ℝ)`. -/
noncomputable def URat.toReal (q : URat) : ℝ :=
  (q.num : ℝ) / (q.den : ℝ)

/-- Exact cross-multiplied value equality `a.num * b.den == b.num * a.den`. -/
@[inline] def URat.eqVal (a b : URat) : Bool :=
  Nat.beq (Nat.mul a.num b.den) (Nat.mul b.num a.den)

/-- Exact cross-multiplied inequality `a.num * b.den ≤ b.num * a.den`. -/
@[inline] def URat.leVal (a b : URat) : Bool :=
  Nat.ble (Nat.mul a.num b.den) (Nat.mul b.num a.den)

/-- Exact cross-multiplied strict inequality `a.num * b.den < b.num * a.den`. -/
@[inline] def URat.ltVal (a b : URat) : Bool :=
  Nat.ble (Nat.add (Nat.mul a.num b.den) 1) (Nat.mul b.num a.den)

theorem URat.den_pos_of_valid {q : URat} (hq : q.valid = true) :
    (0 : ℝ) < (q.den : ℝ) := by
  unfold URat.valid at hq
  have h : 1 ≤ q.den := Nat.le_of_ble_eq_true hq
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h

theorem URat.toReal_nonneg (q : URat) : 0 ≤ q.toReal := by
  unfold URat.toReal
  positivity

theorem URat.toReal_pos_of_pos {q : URat} (hq : q.pos = true) :
    0 < q.toReal := by
  unfold URat.pos at hq
  rw [Bool.and_eq_true] at hq
  have hn : (0 : ℝ) < (q.num : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_ble_eq_true hq.1)
  have hd : (0 : ℝ) < (q.den : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_ble_eq_true hq.2)
  exact div_pos hn hd

theorem URat.toReal_eq_of_eqVal {a b : URat}
    (ha : a.valid = true) (hb : b.valid = true) (hab : a.eqVal b = true) :
    a.toReal = b.toReal := by
  unfold URat.eqVal at hab
  have hnat : a.num * b.den = b.num * a.den := Nat.eq_of_beq_eq_true hab
  have hreal : (a.num : ℝ) * (b.den : ℝ) = (b.num : ℝ) * (a.den : ℝ) := by
    exact_mod_cast hnat
  have had : (a.den : ℝ) ≠ 0 := (a.den_pos_of_valid ha).ne'
  have hbd : (b.den : ℝ) ≠ 0 := (b.den_pos_of_valid hb).ne'
  unfold URat.toReal
  rw [div_eq_div_iff had hbd]
  exact hreal

theorem URat.toReal_le_of_leVal {a b : URat}
    (ha : a.valid = true) (hb : b.valid = true) (hab : a.leVal b = true) :
    a.toReal ≤ b.toReal := by
  unfold URat.leVal at hab
  have hnat : a.num * b.den ≤ b.num * a.den := Nat.le_of_ble_eq_true hab
  have hreal : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by
    exact_mod_cast hnat
  have had : 0 < (a.den : ℝ) := a.den_pos_of_valid ha
  have hbd : 0 < (b.den : ℝ) := b.den_pos_of_valid hb
  unfold URat.toReal
  exact (div_le_div_iff₀ had hbd).mpr hreal

theorem URat.toReal_lt_of_ltVal {a b : URat}
    (ha : a.valid = true) (hb : b.valid = true) (hab : a.ltVal b = true) :
    a.toReal < b.toReal := by
  unfold URat.ltVal at hab
  have hnat : a.num * b.den < b.num * a.den := Nat.le_of_ble_eq_true hab
  have hreal : (a.num : ℝ) * (b.den : ℝ) < (b.num : ℝ) * (a.den : ℝ) := by
    exact_mod_cast hnat
  have had : 0 < (a.den : ℝ) := a.den_pos_of_valid ha
  have hbd : 0 < (b.den : ℝ) := b.den_pos_of_valid hb
  unfold URat.toReal
  exact (div_lt_div_iff₀ had hbd).mpr hreal

/-! ## 2. Signed `2^60`-grid endpoints (`SInt`), intervals (`DInterval`), and 2-jets (`Jet2`) -/

/-- Sign-magnitude integer representing `(if neg then -mag else mag) / 2^60`
using only kernel `Bool` and `Nat` primitives. -/
structure SInt where
  neg : Bool
  mag : Nat
deriving Repr, DecidableEq

/-- Unscaled mathematical integer value of `x : SInt`. -/
def SInt.toInt (x : SInt) : ℤ :=
  if x.neg then -(x.mag : ℤ) else (x.mag : ℤ)

/-- Scaled real value `x.toInt / 2^60`. -/
noncomputable def SInt.toReal (x : SInt) : ℝ :=
  (x.toInt : ℝ) / (prawitzGridScale : ℝ)

/-- Closed outward real interval `[lo.toReal, hi.toReal]`. -/
structure DInterval where
  lo : SInt
  hi : SInt
deriving Repr, DecidableEq

/-- Real membership `I.lo.toReal ≤ x ∧ x ≤ I.hi.toReal`. -/
def DInterval.mem (I : DInterval) (x : ℝ) : Prop :=
  I.lo.toReal ≤ x ∧ x ≤ I.hi.toReal

/-- Whole-panel value, first-derivative, and second-derivative interval triple. -/
structure Jet2 where
  v : DInterval
  d : DInterval
  dd : DInterval
deriving Repr, DecidableEq

/-- Whole-panel `C^2` enclosure predicate on `Set.Icc a b`, directly matching
`setIntegral_Ioc_le_midpoint_add_second_deriv_max` in `PrawitzSmoothing.lean`. -/
def Jet2.EnclosesOn (J : Jet2) (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ F₁ F₂ : ℝ → ℝ,
    (∀ t ∈ Set.Icc a b, HasDerivAt F (F₁ t) t) ∧
    (∀ t ∈ Set.Icc a b, HasDerivAt F₁ (F₂ t) t) ∧
    (∀ t ∈ Set.Icc a b, J.v.mem (F t) ∧ J.d.mem (F₁ t) ∧ J.dd.mem (F₂ t))

/-! ## 3. Fixed whole-panel smooth branch selectors and quadrature specs -/

/-- Smooth branch selector for bounding `x(t)^2` when `a(t) ≤ x(t) ≤ b(t)` across
an entire closed panel `[tL, tR]`:
- `left`: certified `a(t) + b(t) ≤ 0` on `[tL, tR]`, so `x(t)^2 ≤ a(t)^2`.
- `right`: certified `0 ≤ a(t) + b(t)` on `[tL, tR]`, so `x(t)^2 ≤ b(t)^2`.
- `const cap`: certified `a(t)^2 ≤ cap` and `b(t)^2 ≤ cap` on `[tL, tR]`, so
  `x(t)^2 ≤ cap` (constant smooth majorant with zero derivatives). -/
inductive SqChoiceMode where
  | left
  | right
  | const (cap : URat)
deriving Repr, DecidableEq

/-- Whole-panel modulus majorant selector on `[tL, tR]`:
- `one`: trivial bound `1`.
- `line`: `√(1 - u^2 + 2 κ D u^3)` (`u = c t`, `D = rhoHi + hHi`) with strict
  whole-panel radicand positivity.
- `curve`: `√(1 - 2 A_0 (1 - cos(D u)) / D^2)` with `D u ∈ [4, 2π]` and strict
  whole-panel radicand positivity.
- `coord reSq`: `√(sq(cos u, cos u + (rhoHi - 1) u^3 / 6, reSq) + jsquare * u^6)`
  with `u ∈ [0, π]` and strict whole-panel radicand positivity. -/
inductive ModulusMode where
  | one
  | line
  | curve
  | coord (reSq : SqChoiceMode)
deriving Repr, DecidableEq

/-- Whole-panel `‖prawitzKernelK2 t‖` branch selector on `[tL, tR] ⊂ (0, 1)`:
- `exact`: `√((1 - t)^2 + ((1 - t) cos(π t) / sin(π t) + 1 / π)^2)` with
  whole-panel `sin(π t) > 0`.
- `upper`: `(1 - t) √(1 + cotdef(π (1 - t))^2)` on `[3/4, 1)` with
  `π (1 - t) ∈ (0, 1]`. -/
inductive KernelMode where
  | exact
  | upper
deriving Repr, DecidableEq

/-- Whole-panel specification on `[tL, tR] ⊆ [ε, τ]` (low-frequency regime):
- When `smooth = some (modMode, kerMode, errSq)`, all three smooth branches
  (`geom`, `triangle`, and `normal` kernel-difference) are verified smooth on
  `[tL, tR]` and bounded via midpoint+curvature (and Darboux `width * sup`).
- When `smooth = none`, the derivative-free whole-panel Darboux `width * sup`
  enclosure is used on `[tL, tR]`. -/
structure PrawitzLowPanelSpec where
  tL : URat
  tR : URat
  smooth : Option (ModulusMode × KernelMode × SqChoiceMode)
deriving Repr, DecidableEq

/-- Whole-panel specification on `[tL, tR] ⊆ [τ, 1 - ε]` (high-frequency regime):
- When `smooth = some (modMode, kerMode)`, `K(t) * m(t)^n` is verified smooth on
  `[tL, tR]` and bounded via midpoint+curvature (and Darboux `width * sup`).
- When `smooth = none`, the derivative-free whole-panel Darboux `width * sup`
  enclosure is used on `[tL, tR]`. -/
structure PrawitzHighPanelSpec where
  tL : URat
  tR : URat
  smooth : Option (ModulusMode × KernelMode)
deriving Repr, DecidableEq

/-- Certificate for one closed `Hstar = max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P))`
cell `[hLo, hHi]` within a `ρ`-strip `[rhoLo, rhoHi]`. -/
structure PrawitzHCellSpec where
  hLo : URat
  hHi : URat
  zetaLo : URat
  c : URat
  tau : URat
  lowPanels : List PrawitzLowPanelSpec
  highPanels : List PrawitzHighPanelSpec
deriving Repr, DecidableEq

/-- Certificate for one closed `ρ`-strip `[rhoLo, rhoHi]`, consisting of a
verified rational lower bound `betaHiLo ≤ surrogateB rhoHi` and a contiguous
ordered list of `Hstar` cells covering `[h_0, 1]` with `h_0 ≤ betaHiLo`. -/
structure PrawitzRhoStripSpec where
  rhoLo : URat
  rhoHi : URat
  betaHiLo : URat
  cells : List PrawitzHCellSpec
deriving Repr, DecidableEq

/-- Top-level cover certificate for a list of literal sample sizes `ns : List Nat`
across a contiguous ordered list of closed `ρ`-strips covering `[rhoStart, rhoEnd]`
at endpoint cut `eps` against strict score target `target`. -/
structure PrawitzCoverSpec where
  ns : List Nat
  rhoStart : URat
  rhoEnd : URat
  eps : URat
  target : URat
  strips : List PrawitzRhoStripSpec
deriving Repr, DecidableEq

/-! ## 4. Authentic `n = 20` pilot substrip parameters (`ρ ∈ [6/5, 601/500]`) -/

/-- Exact `(hLo, hHi, c, tau)` parameter schedule for the first authentic closed
substrip `ρ ∈ [6/5, 601/500]` in `PLAN.json` (`UNCONDITIONAL_SURROGATE_H_PLAN_V1`,
SHA-256 `26dc2927c567396712103e480b252068f1464bca32463e380aa98064d8a008cd`). -/
structure PrawitzPilotCellParams where
  hLo : URat
  hHi : URat
  c : URat
  tau : URat
deriving Repr, DecidableEq

/-- Endpoint cut `ε = 1 / 1024` from the authentic `cover_v1` schedule. -/
def prawitzDefaultEps : URat := ⟨1, 1024⟩

/-- Target score ceiling `4097 / 10000` (`< esseenConstant`). -/
def prawitzFourierTarget : URat := ⟨4097, 10000⟩

/-- Exact six-cell parameter contract for `n = 20`, `ρ ∈ [6/5, 601/500]`. -/
def prawitzPilotN20SubstripParams : List PrawitzPilotCellParams :=
  [ { hLo := ⟨935619, 1000000⟩,   hHi := ⟨1935619, 2000000⟩,  c := ⟨72, 25⟩, tau := ⟨13, 50⟩ },
    { hLo := ⟨1935619, 2000000⟩,  hHi := ⟨3935619, 4000000⟩,  c := ⟨72, 25⟩, tau := ⟨13, 50⟩ },
    { hLo := ⟨3935619, 4000000⟩,  hHi := ⟨7935619, 8000000⟩,  c := ⟨72, 25⟩, tau := ⟨13, 50⟩ },
    { hLo := ⟨7935619, 8000000⟩,  hHi := ⟨15935619, 16000000⟩, c := ⟨72, 25⟩, tau := ⟨13, 50⟩ },
    { hLo := ⟨15935619, 16000000⟩, hHi := ⟨31935619, 32000000⟩, c := ⟨71, 25⟩, tau := ⟨13, 50⟩ },
    { hLo := ⟨31935619, 32000000⟩, hHi := ⟨1, 1⟩,              c := ⟨71, 25⟩, tau := ⟨13, 50⟩ } ]

end BerryEsseen
