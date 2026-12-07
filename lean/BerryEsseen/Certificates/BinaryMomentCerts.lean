module

public import BerryEsseen.Certificates.Bernstein
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Binary fifth-moment derivative Bernstein certificate (`j:local:entry201:m4lower`)

This file formalizes the active-route univariate Bernstein obligation
`CERT-ATLAS-A7-E5-DERIV-NEG` (`C57` in `certificates/certificate_index.md`,
manuscript anchor `j:local:entry201:m4lower` in `sections/acquisition.tex`):

* For every real `s ∈ [0, 1/4]`,
  `15 / 16 ≤ 3 / 2 - (s^2 + 2 * s)`, and hence `0 < 3 / 2 - (s^2 + 2 * s)`,
  via the exact affine substitution `s = t / 4`.

In `BerryEsseen/Analysis/BinaryHigherMoments.lean`, this polynomial is identified
as the negated numerator of `(d / ds) ((1 - 4 * s + 2 * s^2) / s^(3/2))`, proving
strict decrease of the standardized binary fifth absolute moment on `(0, 1/4]`.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-- Target quadratic polynomial for `CERT-ATLAS-A7-E5-DERIV-NEG` (`C57`),
visibly matching `3/2 - (s^2 + 2 * s)` in `target_registry.json`. -/
def certAtlasA7E5DerivNegPoly (s : ℝ) : ℝ :=
  3 / 2 - (s ^ 2 + 2 * s)

/-- Exact degree-2 rational Bernstein coefficients of `certAtlasA7E5DerivNegPoly`
on `[0, 1/4]` under `s = t / 4`. -/
def certAtlasA7E5DerivNegCoeffs : Fin 3 → ℚ :=
  ![3 / 2, 5 / 4, 15 / 16]

/-- Exact polynomial-to-Bernstein identity under `s = t / 4`. -/
theorem certAtlasA7E5DerivNeg_bernstein_eq (t : ℝ) :
    certAtlasA7E5DerivNegPoly (t / 4) =
      bernsteinExpansion 2 (fun i => (certAtlasA7E5DerivNegCoeffs i : ℝ)) t := by
  unfold certAtlasA7E5DerivNegPoly certAtlasA7E5DerivNegCoeffs bernsteinExpansion bernsteinBasis
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num [Nat.choose]
  ring

/-- Every Bernstein coefficient of `CERT-ATLAS-A7-E5-DERIV-NEG` on `[0, 1/4]`
is at least `15 / 16` (attained at `i = 2`, i.e. `s = 1/4`). -/
theorem certAtlasA7E5DerivNeg_coeffs_ge (i : Fin 3) :
    (15 / 16 : ℚ) ≤ certAtlasA7E5DerivNegCoeffs i := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  norm_num [certAtlasA7E5DerivNegCoeffs]

/-- Quantitative lower margin `15 / 16 ≤ 3 / 2 - (s^2 + 2 * s)` across the
entire closed interval `[0, 1/4]`. -/
theorem certAtlasA7E5DerivNeg_ge_margin {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 4 : ℝ)) :
    (15 / 16 : ℝ) ≤ 3 / 2 - (s ^ 2 + 2 * s) := by
  have hs' : s ∈ Set.Icc ((0 : ℚ) : ℝ) ((1 / 4 : ℚ) : ℝ) := by
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hs
  have hf : ∀ t : ℝ, certAtlasA7E5DerivNegPoly
      (((0 : ℚ) : ℝ) + (((1 / 4 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)) * t) =
      bernsteinExpansion 2 (fun i => (certAtlasA7E5DerivNegCoeffs i : ℝ)) t := by
    intro t
    have hsub : ((0 : ℚ) : ℝ) + (((1 / 4 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)) * t = t / 4 := by
      norm_num
      ring
    rw [hsub]
    exact certAtlasA7E5DerivNeg_bernstein_eq t
  have h := bernstein_ge_on_Icc_rat (a := 0) (b := 1 / 4)
    (m := 15 / 16) (by norm_num) hf certAtlasA7E5DerivNeg_coeffs_ge hs'
  simpa only [certAtlasA7E5DerivNegPoly, Rat.cast_div, Rat.cast_ofNat] using h

/-- Formalized target `CERT-ATLAS-A7-E5-DERIV-NEG` (`C57`, `j:local:entry201:m4lower`):
strict positivity `0 < 3 / 2 - (s^2 + 2 * s)` throughout the closed interval `[0, 1/4]`. -/
theorem certAtlasA7E5DerivNeg_pos {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 4 : ℝ)) :
    0 < 3 / 2 - (s ^ 2 + 2 * s) :=
  lt_of_lt_of_le (by norm_num) (certAtlasA7E5DerivNeg_ge_margin hs)

end BerryEsseen
