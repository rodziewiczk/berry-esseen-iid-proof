module

public import BerryEsseen.Certificates.Bernstein
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Support-scale polynomial and Bernstein certificates (`j:local:support:scale`)

This file formalizes the three active-route algebraic obligations at manuscript
anchor `j:local:support:scale` (`sections/acquisition.tex`, Lemma
`j:local:support:scale`(i), `C32`–`C34` in `certificates/certificate_index.md`):

1. `CERT-SUPPORT-SCALE-ID-LOWER` (`C32`, polynomial identity):
   `(1 - x) * (1 + (1/2) * x)^2 - 1 = -(3/4) * x^2 - (1/4) * x^3`.

2. `CERT-SUPPORT-SCALE-ID-UPPER` (`C33`, polynomial identity):
   `(1 - x) * (1 + (1/2) * x + (48/125) * x^2)^2 - 1 = x^2 * certSupportScalePosPoly x`,
   where `48 / 125 = 384 / 1000`.

3. `CERT-SUPPORT-SCALE-POS` (`C34`, univariate Bernstein certificate):
   for every real `x ∈ [0, 1/36]`,
   `823 / 4050000 ≤ certSupportScalePosPoly x`, and hence `0 < certSupportScalePosPoly x`,
   via the exact affine substitution `x = t / 36`.

We also evaluate `certSupportScalePosPoly` at `x = 1 / 36` (where the minimum
`823 / 4050000` is attained) and at `x = 1 / 35` (where it is strictly negative,
`-416453 / 1339843750 < 0`), witnessing the exact integer threshold `n ≥ 36`.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-! ## Certificate `CERT-SUPPORT-SCALE-ID-LOWER` (`C32`, `j:local:support:scale`) -/

/-- Formalized polynomial identity `CERT-SUPPORT-SCALE-ID-LOWER` (`C32`):
`(1 - x) * (1 + (1/2) * x)^2 - 1 = -(3/4) * x^2 - (1/4) * x^3`. -/
theorem certSupportScaleLowerId (x : ℝ) :
    (1 - x) * (1 + (1 / 2 : ℝ) * x) ^ 2 - 1 =
      -(3 / 4 : ℝ) * x ^ 2 - (1 / 4 : ℝ) * x ^ 3 := by
  ring

/-! ## Certificates `CERT-SUPPORT-SCALE-ID-UPPER` (`C33`) and `CERT-SUPPORT-SCALE-POS` (`C34`) -/

/-- Target cubic polynomial for `CERT-SUPPORT-SCALE-POS` (`C34`), visibly matching
the `expr` specification in `certificates/analytic_interfaces/target_registry.json`:
`(2 * (48/125) - 3/4) - (48/125 + 1/4) * x + ((48/125)^2 - 48/125) * x^2 - (48/125)^2 * x^3`. -/
def certSupportScalePosPoly (x : ℝ) : ℝ :=
  (2 * (48 / 125 : ℝ) - 3 / 4) - (48 / 125 + 1 / 4) * x +
    ((48 / 125 : ℝ) ^ 2 - 48 / 125) * x ^ 2 - (48 / 125 : ℝ) ^ 2 * x ^ 3

/-- Formalized polynomial identity `CERT-SUPPORT-SCALE-ID-UPPER` (`C33`):
`(1 - x) * (1 + (1/2) * x + (48/125) * x^2)^2 - 1 = x^2 * certSupportScalePosPoly x`. -/
theorem certSupportScaleUpperId (x : ℝ) :
    (1 - x) * (1 + (1 / 2 : ℝ) * x + (48 / 125 : ℝ) * x ^ 2) ^ 2 - 1 =
      x ^ 2 * certSupportScalePosPoly x := by
  unfold certSupportScalePosPoly
  ring

/-- Exact degree-3 rational Bernstein coefficients of `certSupportScalePosPoly`
on `[0, 1/36]` under `x = t / 36`. -/
def certSupportScalePosCoeffs : Fin 4 → ℚ :=
  ![9 / 500, 131 / 10800, 62759 / 10125000, 823 / 4050000]

/-- Exact polynomial-to-Bernstein identity under `x = t / 36`. -/
theorem certSupportScalePos_bernstein_eq (t : ℝ) :
    certSupportScalePosPoly (t / 36) =
      bernsteinExpansion 3 (fun i => (certSupportScalePosCoeffs i : ℝ)) t := by
  unfold certSupportScalePosPoly certSupportScalePosCoeffs bernsteinExpansion bernsteinBasis
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num [Nat.choose]
  ring

/-- Every Bernstein coefficient of `CERT-SUPPORT-SCALE-POS` on `[0, 1/36]` is at
least `823 / 4050000` (attained at `i = 3`, i.e. `x = 1/36`). -/
theorem certSupportScalePos_coeffs_ge (i : Fin 4) :
    (823 / 4050000 : ℚ) ≤ certSupportScalePosCoeffs i := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  norm_num [certSupportScalePosCoeffs]

/-- Formalized target `CERT-SUPPORT-SCALE-POS` (`C34`, `j:local:support:scale`):
quantitative lower bound `823 / 4050000 ≤ certSupportScalePosPoly x` across the
entire closed interval `[0, 1/36]`. -/
theorem certSupportScalePos_ge_margin {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 36 : ℝ)) :
    (823 / 4050000 : ℝ) ≤ certSupportScalePosPoly x := by
  have hx' : x ∈ Set.Icc ((0 : ℚ) : ℝ) ((1 / 36 : ℚ) : ℝ) := by
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hx
  have hf : ∀ t : ℝ, certSupportScalePosPoly
      (((0 : ℚ) : ℝ) + (((1 / 36 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)) * t) =
      bernsteinExpansion 3 (fun i => (certSupportScalePosCoeffs i : ℝ)) t := by
    intro t
    have hsub : ((0 : ℚ) : ℝ) + (((1 / 36 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)) * t = t / 36 := by
      norm_num
      ring
    rw [hsub]
    exact certSupportScalePos_bernstein_eq t
  have h := bernstein_ge_on_Icc_rat (a := 0) (b := 1 / 36)
    (m := 823 / 4050000) (by norm_num) hf certSupportScalePos_coeffs_ge hx'
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Strict positivity of `certSupportScalePosPoly` throughout the closed interval
`[0, 1/36]`. -/
theorem certSupportScalePos_pos {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 36 : ℝ)) :
    0 < certSupportScalePosPoly x :=
  lt_of_lt_of_le (by norm_num) (certSupportScalePos_ge_margin hx)

/-- Exact attainment of the minimum margin `823 / 4050000` at the right endpoint
`x = 1 / 36`. -/
theorem certSupportScalePos_at_inv36 :
    certSupportScalePosPoly (1 / 36 : ℝ) = 823 / 4050000 := by
  unfold certSupportScalePosPoly
  norm_num

/-- Exact value at `x = 1 / 35`, witnessing the sign change immediately past `1 / 36`. -/
theorem certSupportScalePos_at_inv35 :
    certSupportScalePosPoly (1 / 35 : ℝ) = -416453 / 1339843750 := by
  unfold certSupportScalePosPoly
  norm_num

/-- Strict negativity at `x = 1 / 35`. -/
theorem certSupportScalePos_neg_at_inv35 :
    certSupportScalePosPoly (1 / 35 : ℝ) < 0 := by
  rw [certSupportScalePos_at_inv35]
  norm_num

end BerryEsseen
