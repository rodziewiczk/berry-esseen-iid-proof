module

public import BerryEsseen.Certificates.Bernstein2D
public import Mathlib.Data.Fin.VecNotation

/-!
# Radial pricing, `K_1` cancellation, and `K_q` SOS certificates (`C40`–`C43`, `C59`–`C61`)

This file formalizes seven active-route obligations from
`certificates/analytic_interfaces/target_registry.json` and
`certificates/analytic_interfaces/certificates.json` in `sections/acquisition.tex`:

1. **`CERT-ATLAS-RADIAL-MASS` (`C40`, `j:local:re:pricing`):**
   `(x - 1)^2 * (x + 1/2) = x^3 - (3/2) * x^2 + 1/2`.
2. **`CERT-ATLAS-RADIAL-M4` (`C41`, `j:local:re:pricing`):**
   `(x - 1)^2 * (x + 1)^2 = x^4 - 2 * x^2 + 1`.
3. **`CERT-ATLAS-RADIAL-M5` (`C42`, `j:local:re:pricing`):**
   `(x - 1)^2 * (x^3 + 2 * x^2 + 3 * x + 3/2) = x^5 - (5/2) * x^2 + 3/2`.
4. **`CERT-ATLAS-RADIAL-K1` (`C43`, `j:local:re:pricing`):**
   `(x - 1)^2 * x * (x + 2 - (3/2) * r) = x^4 - 3 * x^2 + 2 * x - (3/2) * r * (x^3 - 2 * x^2 + x)`.
5. **`CERT-ATLAS-A5-KCANCEL-UPPER` (`C59`, `j:local:mom:K-cancellation`):**
   bivariate Bernstein nonnegativity on `[0, 6] × [1, 37/20]` with uniform
   subdivision `splits = [4, 2]` (8 subrectangles of degree `(2, 1)`), proving
   `0 ≤ (u + 1/2) * (96 - 18 * r) - 13 * u * (u + 2 - (3/2) * r)` together with
   exact vanishing along the boundary edge `u = 6` (`r ∈ ℝ`).
6. **`CERT-ATLAS-A5-KCANCEL-LOWER` (`C60`, `j:local:mom:K-cancellation`):**
   bivariate Bernstein lower bound (`≥ 627 / 20 > 0`) on `[0, 6] × [1, 37/20]`
   with uniform subdivision `splits = [4, 2]`, proving
   `0 ≤ (u + 1/2) * (96 - 18 * r) + 13 * u * (u + 2 - (3/2) * r)`.
7. **`CERT-ATLAS-A5-KQ-SOS` (`C61`, `j:local:mom:K-bounds`):**
   `(8/27) * r^3 - ((1/2) * r * y^2 - (1/4) * y^3) = (1/108) * (3 * y - 4 * r)^2 * (3 * y + 2 * r)`.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-! ## `C40`–`C43`: Radial pricing polynomial identities (`j:local:re:pricing`) -/

/-- `CERT-ATLAS-RADIAL-MASS` (`C40`, manuscript anchor `j:local:re:pricing`):
exact expansion of the radial pricing density `(x - 1)^2 * (x + 1/2)`. -/
theorem certAtlasRadialMass (x : ℝ) :
    (x - 1) ^ 2 * (x + 1 / 2) = x ^ 3 - (3 / 2 : ℝ) * x ^ 2 + 1 / 2 := by
  ring

/-- `CERT-ATLAS-RADIAL-M4` (`C41`, manuscript anchor `j:local:re:pricing`):
exact fourth-moment radial expansion `(x - 1)^2 * (x + 1)^2 = x^4 - 2 * x^2 + 1`. -/
theorem certAtlasRadialM4 (x : ℝ) :
    (x - 1) ^ 2 * (x + 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := by
  ring

/-- `CERT-ATLAS-RADIAL-M5` (`C42`, manuscript anchor `j:local:re:pricing`):
exact fifth-moment radial expansion
`(x - 1)^2 * (x^3 + 2 * x^2 + 3 * x + 3/2) = x^5 - (5/2) * x^2 + 3/2`. -/
theorem certAtlasRadialM5 (x : ℝ) :
    (x - 1) ^ 2 * (x ^ 3 + 2 * x ^ 2 + 3 * x + 3 / 2) =
      x ^ 5 - (5 / 2 : ℝ) * x ^ 2 + 3 / 2 := by
  ring

/-- `CERT-ATLAS-RADIAL-K1` (`C43`, manuscript anchor `j:local:re:pricing`):
exact `K_1 + 3 * r * beta` radial kernel expansion. -/
theorem certAtlasRadialK1 (x r : ℝ) :
    (x - 1) ^ 2 * x * (x + 2 - (3 / 2 : ℝ) * r) =
      x ^ 4 - 3 * x ^ 2 + 2 * x - (3 / 2 : ℝ) * r * (x ^ 3 - 2 * x ^ 2 + x) := by
  ring

/-! ## `C59`: `CERT-ATLAS-A5-KCANCEL-UPPER` (`j:local:mom:K-cancellation`) -/

/-- Target polynomial `(u + 1/2) * (96 - 18 * r) - 13 * u * (u + 2 - (3/2) * r)`
of `CERT-ATLAS-A5-KCANCEL-UPPER` (`C59`). -/
def certAtlasA5KCancelUpperPoly (u r : ℝ) : ℝ :=
  (u + 1 / 2) * (96 - 18 * r) - 13 * u * (u + 2 - (3 / 2 : ℝ) * r)

/-- Exact degree-`(2, 1)` Bernstein coefficient tables for `CERT-ATLAS-A5-KCANCEL-UPPER`
across the `4 × 2` uniform subdivision of `[0, 6] × [1, 37/20]`. -/
def certAtlasA5KCancelUpperCoeffs : Fin 4 → Fin 2 → Fin 3 → Fin 2 → ℚ :=
  ![![![![39, 1407 / 40], ![741 / 8, 28569 / 320], ![117, 18261 / 160]],
      ![![1407 / 40, 627 / 20], ![28569 / 320, 13749 / 160], ![18261 / 160, 8901 / 80]]],
    ![![![117, 18261 / 160], ![1131 / 8, 8895 / 64], ![273 / 2, 10767 / 80]],
      ![![18261 / 160, 8901 / 80], ![8895 / 64, 4371 / 32], ![10767 / 80, 5307 / 40]]],
    ![![![273 / 2, 10767 / 80], ![1053 / 8, 41661 / 320], ![195 / 2, 15447 / 160]],
      ![![10767 / 80, 5307 / 40], ![41661 / 320, 20601 / 160], ![15447 / 160, 7647 / 80]]],
    ![![![195 / 2, 15447 / 160], ![507 / 8, 20127 / 320], ![0, 0]],
      ![![15447 / 160, 7647 / 80], ![20127 / 320, 9987 / 160], ![0, 0]]]]

/-- Kernel-checked polynomial-to-Bernstein identity on all `4 × 2 = 8` uniform
subrectangles of `[0, 6] × [1, 37/20]` for `CERT-ATLAS-A5-KCANCEL-UPPER`. -/
theorem certAtlasA5KCancelUpper_bernstein_eq
    (j₁ : Fin 4) (j₂ : Fin 2) (t₁ t₂ : ℝ) :
    certAtlasA5KCancelUpperPoly
        (uniformGridPoint ((0 : ℚ) : ℝ) ((6 : ℚ) : ℝ) 4 j₁ +
          ((((6 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)) / (4 : ℝ)) * t₁)
        (uniformGridPoint ((1 : ℚ) : ℝ) ((37 / 20 : ℚ) : ℝ) 2 j₂ +
          ((((37 / 20 : ℚ) : ℝ) - ((1 : ℚ) : ℝ)) / (2 : ℝ)) * t₂) =
      bernsteinExpansion2D 2 1
        (fun i₁ i₂ => (certAtlasA5KCancelUpperCoeffs j₁ j₂ i₁ i₂ : ℝ)) t₁ t₂ := by
  unfold certAtlasA5KCancelUpperPoly uniformGridPoint bernsteinExpansion2D
    bernsteinBasis2D bernsteinBasis certAtlasA5KCancelUpperCoeffs
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases j₁ <;> fin_cases j₂ <;>
    · norm_num [Nat.choose]
      ring

/-- Every Bernstein coefficient across all 8 subrectangles of
`CERT-ATLAS-A5-KCANCEL-UPPER` is nonnegative. -/
theorem certAtlasA5KCancelUpper_coeffs_nonneg
    (j₁ : Fin 4) (j₂ : Fin 2) (i₁ : Fin 3) (i₂ : Fin 2) :
    (0 : ℚ) ≤ certAtlasA5KCancelUpperCoeffs j₁ j₂ i₁ i₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    norm_num [certAtlasA5KCancelUpperCoeffs]

/-- `CERT-ATLAS-A5-KCANCEL-UPPER` (`C59`, `j:local:mom:K-cancellation`):
nonnegativity of `certAtlasA5KCancelUpperPoly u r` for every `u ∈ [0, 6]`
and `r ∈ [1, 37/20]`. -/
theorem certAtlasA5KCancelUpper_nonneg {u r : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) (37 / 20)) :
    0 ≤ certAtlasA5KCancelUpperPoly u r := by
  have hu' : u ∈ Set.Icc ((0 : ℚ) : ℝ) ((6 : ℚ) : ℝ) := by norm_num; exact hu
  have hr' : r ∈ Set.Icc ((1 : ℚ) : ℝ) ((37 / 20 : ℚ) : ℝ) := by norm_num; exact hr
  exact bernstein2D_subdiv_nonneg_on_box_rat
    (a₁ := 0) (b₁ := 6) (a₂ := 1) (b₂ := 37 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    certAtlasA5KCancelUpper_bernstein_eq
    certAtlasA5KCancelUpper_coeffs_nonneg hu' hr'

/-- Exact boundary equality: `certAtlasA5KCancelUpperPoly 6 r = 0` for every real `r`,
confirming that `CERT-ATLAS-A5-KCANCEL-UPPER` is sharp along the entire edge `u = 6`. -/
theorem certAtlasA5KCancelUpper_eq_zero_at_six (r : ℝ) :
    certAtlasA5KCancelUpperPoly 6 r = 0 := by
  unfold certAtlasA5KCancelUpperPoly
  ring

/-- Formal refutation of strict positivity of `certAtlasA5KCancelUpperPoly`
on `[0, 6] × [1, 37/20]` (equality holds along `u = 6`). -/
theorem not_forall_certAtlasA5KCancelUpper_pos :
    ¬ (∀ u ∈ Set.Icc (0 : ℝ) 6, ∀ r ∈ Set.Icc (1 : ℝ) (37 / 20),
      0 < certAtlasA5KCancelUpperPoly u r) := by
  intro h
  have hpos := h 6 ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩
  rw [certAtlasA5KCancelUpper_eq_zero_at_six] at hpos
  exact lt_irrefl 0 hpos

/-! ## `C60`: `CERT-ATLAS-A5-KCANCEL-LOWER` (`j:local:mom:K-cancellation`) -/

/-- Target polynomial `(u + 1/2) * (96 - 18 * r) + 13 * u * (u + 2 - (3/2) * r)`
of `CERT-ATLAS-A5-KCANCEL-LOWER` (`C60`). -/
def certAtlasA5KCancelLowerPoly (u r : ℝ) : ℝ :=
  (u + 1 / 2) * (96 - 18 * r) + 13 * u * (u + 2 - (3 / 2 : ℝ) * r)

/-- Exact degree-`(2, 1)` Bernstein coefficient tables for `CERT-ATLAS-A5-KCANCEL-LOWER`
across the `4 × 2` uniform subdivision of `[0, 6] × [1, 37/20]`. -/
def certAtlasA5KCancelLowerCoeffs : Fin 4 → Fin 2 → Fin 3 → Fin 2 → ℚ :=
  ![![![![39, 1407 / 40], ![819 / 8, 27711 / 320], ![195, 26763 / 160]],
      ![![1407 / 40, 627 / 20], ![27711 / 320, 11331 / 160], ![26763 / 160, 11163 / 80]]],
    ![![![195, 26763 / 160], ![2301 / 8, 79341 / 320], ![819 / 2, 28629 / 80]],
      ![![26763 / 160, 11163 / 80], ![79341 / 320, 33321 / 160], ![28629 / 80, 12249 / 40]]],
    ![![![819 / 2, 28629 / 80], ![4251 / 8, 149691 / 320], ![1365 / 2, 97113 / 160]],
      ![![28629 / 80, 12249 / 40], ![149691 / 320, 64671 / 160], ![97113 / 160, 42513 / 80]]],
    ![![![1365 / 2, 97113 / 160], ![6669 / 8, 238761 / 320], ![1014, 18291 / 20]],
      ![![97113 / 160, 42513 / 80], ![238761 / 320, 105381 / 160], ![18291 / 20, 8151 / 10]]]]

/-- Kernel-checked polynomial-to-Bernstein identity on all `4 × 2 = 8` uniform
subrectangles of `[0, 6] × [1, 37/20]` for `CERT-ATLAS-A5-KCANCEL-LOWER`. -/
theorem certAtlasA5KCancelLower_bernstein_eq
    (j₁ : Fin 4) (j₂ : Fin 2) (t₁ t₂ : ℝ) :
    certAtlasA5KCancelLowerPoly
        (uniformGridPoint ((0 : ℚ) : ℝ) ((6 : ℚ) : ℝ) 4 j₁ +
          ((((6 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)) / (4 : ℝ)) * t₁)
        (uniformGridPoint ((1 : ℚ) : ℝ) ((37 / 20 : ℚ) : ℝ) 2 j₂ +
          ((((37 / 20 : ℚ) : ℝ) - ((1 : ℚ) : ℝ)) / (2 : ℝ)) * t₂) =
      bernsteinExpansion2D 2 1
        (fun i₁ i₂ => (certAtlasA5KCancelLowerCoeffs j₁ j₂ i₁ i₂ : ℝ)) t₁ t₂ := by
  unfold certAtlasA5KCancelLowerPoly uniformGridPoint bernsteinExpansion2D
    bernsteinBasis2D bernsteinBasis certAtlasA5KCancelLowerCoeffs
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases j₁ <;> fin_cases j₂ <;>
    · norm_num [Nat.choose]
      ring

/-- Every Bernstein coefficient across all 8 subrectangles of
`CERT-ATLAS-A5-KCANCEL-LOWER` is bounded below by the global minimum `627 / 20`
(attained at the corner `(u, r) = (0, 37/20)`). -/
theorem certAtlasA5KCancelLower_coeffs_ge
    (j₁ : Fin 4) (j₂ : Fin 2) (i₁ : Fin 3) (i₂ : Fin 2) :
    (627 / 20 : ℚ) ≤ certAtlasA5KCancelLowerCoeffs j₁ j₂ i₁ i₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    norm_num [certAtlasA5KCancelLowerCoeffs]

/-- Explicit margin lower bound `627 / 20 ≤ certAtlasA5KCancelLowerPoly u r`
throughout `[0, 6] × [1, 37/20]`. -/
theorem certAtlasA5KCancelLower_ge_margin {u r : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) (37 / 20)) :
    (627 / 20 : ℝ) ≤ certAtlasA5KCancelLowerPoly u r := by
  have hu' : u ∈ Set.Icc ((0 : ℚ) : ℝ) ((6 : ℚ) : ℝ) := by norm_num; exact hu
  have hr' : r ∈ Set.Icc ((1 : ℚ) : ℝ) ((37 / 20 : ℚ) : ℝ) := by norm_num; exact hr
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    bernstein2D_subdiv_ge_on_box_rat
      (a₁ := 0) (b₁ := 6) (a₂ := 1) (b₂ := 37 / 20) (m := 627 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      certAtlasA5KCancelLower_bernstein_eq
      certAtlasA5KCancelLower_coeffs_ge hu' hr'

/-- `CERT-ATLAS-A5-KCANCEL-LOWER` (`C60`, `j:local:mom:K-cancellation`):
nonnegativity of `certAtlasA5KCancelLowerPoly u r` for every `u ∈ [0, 6]`
and `r ∈ [1, 37/20]`. -/
theorem certAtlasA5KCancelLower_nonneg {u r : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) (37 / 20)) :
    0 ≤ certAtlasA5KCancelLowerPoly u r :=
  le_trans (by norm_num) (certAtlasA5KCancelLower_ge_margin hu hr)

/-! ## `C61`: `CERT-ATLAS-A5-KQ-SOS` (`j:local:mom:K-bounds`) -/

/-- `CERT-ATLAS-A5-KQ-SOS` (`C61`, manuscript anchor `j:local:mom:K-bounds`):
exact sum-of-squares-type factorization bounding `(1/2) * r * y^2 - (1/4) * y^3`
by `(8/27) * r^3` on `y ≥ 0`, `r ≥ 0`. -/
theorem certAtlasA5KqSos (y r : ℝ) :
    (8 / 27 : ℝ) * r ^ 3 - ((1 / 2 : ℝ) * r * y ^ 2 - (1 / 4 : ℝ) * y ^ 3) =
      (1 / 108 : ℝ) * (3 * y - 4 * r) ^ 2 * (3 * y + 2 * r) := by
  ring

end BerryEsseen
