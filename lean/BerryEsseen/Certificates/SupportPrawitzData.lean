module

public import BerryEsseen.Certificates.PrawitzCellData

/-!
# Certificate Data Structures for Bounded-Support Finite Fourier Exclusions

This module defines the pure finite certificate types for bounded-support Prawitz
quadrature (`j:finite:small-fourier` and `j:finite:two-corners`), parameterized by
per-strip support radius `R : URat`, `(h, |β|)` moment subcells with signwise Hankel
linear witnesses `(sWit, tWit)`, real-part lower/upper Taylor modes (`ReLoMode`,
`ReHiMode`), and exact finite-power two-corner low-frequency panels (`SupportLowMode.twoCorner`).

All executable checkers and real soundness proofs live in
`BerryEsseen.Certificates.SupportPrawitzChecker`.
-/

@[expose] public section

namespace BerryEsseen

/-- Real-part lower-bound selector for `(marginalCharFun P u).re`:
- `cos`: anchored lower bound `cos u` on `u ∈ [0, π]`.
- `poly6`: bounded-support sextic lower bound
  `1 - u^2 / 2 + rhoLo^2 * u^4 * (1 - R^2 * u^2 / 30) / 24` on `R^2 * u^2 ≤ 30`. -/
inductive ReLoMode where
  | cos
  | poly6
deriving Repr, DecidableEq

/-- Real-part upper-bound selector for `(marginalCharFun P u).re`:
- `cosAdd`: anchored upper bound `cos u + (rhoHi - 1) * u^3 / 6` on `u ∈ [0, π]`.
- `poly4`: fourth-moment quartic upper bound `1 - u^2 / 2 + M_4 * u^4 / 24` for `u ≥ 0`. -/
inductive ReHiMode where
  | cosAdd
  | poly4
deriving Repr, DecidableEq

/-- Bounded-support modulus majorant selector on `[tL, tR]`:
- `one`: trivial bound `1`.
- `line`: cubic-cosine line bound `√(1 - u^2 + 2 κ D u^3)` using subcell `D`-ceiling.
- `curve`: curved profile bound `√(1 - 2 A_0 (1 - cos(D u)) / D^2)` on `D u ∈ [4, 2π]`.
- `coord reLo reHi reSq`: coordinate-disk bound from `[reLo(u), reHi(u)]` and `jsquare * u^6`. -/
inductive SupportModulusMode where
  | one
  | line
  | curve
  | coord (reLo : ReLoMode) (reHi : ReHiMode) (reSq : SqChoiceMode)
deriving Repr, DecidableEq

/-- Low-frequency panel mode on `[tL, tR] ⊂ (0, 1)`:
- `darboux`: derivative-free fallback on `[tL, tR]`.
- `geom modMode kerMode reLo reHi errSq`: geometric/triangle difference bound with
  divided-`u^3` real-part residual `[δ_0(u), δ_1(u)]`.
- `twoCorner kerMode reLo reHi`: exact finite-power two-corner rectangle majorant
  (`Lemma j:finite:two-corners`) integrated via convex-trapezoid + curvature quadrature. -/
inductive SupportLowMode where
  | darboux
  | geom (modMode : SupportModulusMode) (kerMode : KernelMode)
      (reLo : ReLoMode) (reHi : ReHiMode) (errSq : SqChoiceMode)
  | twoCorner (kerMode : KernelMode) (reLo : ReLoMode) (reHi : ReHiMode)
deriving Repr, DecidableEq

/-- Single low-frequency panel `[tL, tR]` inside `[eps, tau]`. -/
structure SupportLowPanelSpec where
  tL : URat
  tR : URat
  mode : SupportLowMode
deriving Repr, DecidableEq

/-- Single high-frequency panel `[tL, tR]` inside `[tau, 1 - eps]`. -/
structure SupportHighPanelSpec where
  tL : URat
  tR : URat
  smooth : Option (SupportModulusMode × KernelMode)
deriving Repr, DecidableEq

/-- Single `|β|` subcell `[betaLo, betaHi]` inside an `h`-slice `[hLo, hHi]`, carrying
linear signwise Hankel witnesses `0 ≤ tWit ≤ sWit`, scale `c`, split `tau`, and
contiguous low/high quadrature panels. -/
structure SupportSubcellSpec where
  betaLo : URat
  betaHi : URat
  sWit : URat
  tWit : URat
  c : URat
  tau : URat
  lowPanels : List SupportLowPanelSpec
  highPanels : List SupportHighPanelSpec
deriving Repr, DecidableEq

/-- Contiguous `h = absFirstMoment P` slice `[hLo, hHi]` containing a contiguous
`|β|`-partition `subcells` starting at `0` and covering all feasible `|signedSecondMoment P|`. -/
structure SupportHGroupSpec where
  hLo : URat
  hHi : URat
  subcells : List SupportSubcellSpec
deriving Repr, DecidableEq

/-- Closed `ρ`-strip `[rhoLo, rhoHi]` under almost-everywhere support cap `|X| ≤ R`,
carrying rational witnesses for `surrogateB`:
- `bRhoHiLo`: lower witness `bRhoHiLo^2 + rhoHi * bRhoHiLo ≤ 2` (`bRhoHiLo ≤ surrogateB rhoHi`),
- `bRhoHiHi`: upper witness `2 ≤ bRhoHiHi^2 + rhoHi * bRhoHiHi` (`surrogateB rhoHi ≤ bRhoHiHi`,
  used when `R^2 ≤ rhoLo^2 + 8`),
- `bRhoLoHi`: upper witness `2 ≤ bRhoLoHi^2 + rhoLo * bRhoLoHi` (`surrogateB rhoLo ≤ bRhoLoHi`),
- `sRhoLo`: square-root witness `sRhoLo^2 ≤ rhoLo^2 + 8` and `sRhoLo ≤ R` (used when
  `R^2 > rhoLo^2 + 8`). -/
structure SupportStripSpec where
  rhoLo : URat
  rhoHi : URat
  R : URat
  bRhoHiLo : URat
  bRhoHiHi : URat
  bRhoLoHi : URat
  sRhoLo : URat
  hGroups : List SupportHGroupSpec
deriving Repr, DecidableEq

/-- Multi-strip bounded-support Prawitz cover on `[rhoStart, rhoEnd]` for index set `ns`. -/
structure SupportCoverSpec where
  ns : List Nat
  rhoStart : URat
  rhoEnd : URat
  eps : URat
  target : URat
  strips : List SupportStripSpec
deriving Repr, DecidableEq

end BerryEsseen
