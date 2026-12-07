module

public import BerryEsseen.Analysis.GaussianTailBounds

/-!
# Registered Analytic-Interface Certificates for the Finite Base (`C21`–`C31`)

This module proves all remaining registered analytic-interface obligations `C21`–`C31`
from `certificates/certificate_index.md` (`j:finite:chapter`), completing 73/73 (`100%`)
kernel-verified coverage of the manuscript's registered certificate obligations:

- `C21` (`CERT-FINITE-CONST-K2`): `2 / 5 < 2 * √2 / 7 < 405 / 1000 < esseenConstant`.
- `C22` (`CERT-FINITE-CONST-K3`): `2 / 5 < 59 * √3 / 250 < 409 / 1000 < esseenConstant`.
- `C23` (`CERT-FINITE-N2-SUPPORT-SHIFT`): positive-coefficient shift of `P₂(6 + s) - 2`,
  together with the unconditional Cantelli-based shift `cantelliSupportShiftN2`.
- `C24` (`CERT-FINITE-N3-SUPPORT-SHIFT`): positive-coefficient shift of `P₃(6 + s) - 3`,
  together with the unconditional Cantelli-based shift `cantelliSupportShiftN3`.
- `C25` (`CERT-FINITE-N4-GAUSS-CUBIC`): exact sum-of-squares decomposition on `[0, 3]` and
  the global third-Hermite Gaussian derivative bound `|gaussianDensityD3 x| < 3 / 5`.
- `C26` (`CERT-FINITE-N4-B4-NEG`): negativity of `B₄(R)` on `[4, ∞)`.
- `C27` (`CERT-FINITE-N4-INEW-NEG`): negativity of the `n = 4` contact upper bound on `[101/25, ∞)`.
- `C28` (`CERT-FINITE-N4-REF-CONVEX`): positivity of `9 + 9b² + 15b⁴ - b⁶` on `[-1, 1]`.
- `C29` (`CERT-CONST-PHI-NEG5-TAIL`): `0 ≤ gaussianCDF (-5) ≤ 3 / 10000000` (proved in
  `BerryEsseen.Analysis.GaussianTailBounds.certConstPhiNeg5Tail`).
- `C30` (`CERT-FINITE-WEIGHTED-EXCL-P52`): strict weighted floor exclusion on `P₅₂`.
- `C31` (`CERT-FINITE-WEIGHTED-EXCL-P53`): strict weighted floor exclusion on `P₅₃`.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory

namespace BerryEsseen

/-! ## `C21` and `C22`: Starting-case constants `K₂ = 2√2 / 7` and `K₃ = 59√3 / 250` -/

/-- The sharp two-summand upper-bound constant `K₂ = 2√2 / 7` (`j:finite:n123`). -/
def finiteConstK2 : ℝ := 2 * Real.sqrt 2 / 7

/-- The three-summand majorant constant `K₃ = 59√3 / 250` (`j:finite:n123`). -/
def finiteConstK3 : ℝ := 59 * Real.sqrt 3 / 250

/-- `CERT-FINITE-CONST-K2` (`C21`, lower bound): `2 / 5 < 2 * √2 / 7`. -/
theorem certFiniteConstK2_lower : (2 / 5 : ℝ) < finiteConstK2 := by
  unfold finiteConstK2
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  nlinarith

/-- `CERT-FINITE-CONST-K2` (`C21`, upper bound): `2 * √2 / 7 < 405 / 1000`. -/
theorem certFiniteConstK2_upper : finiteConstK2 < (405 / 1000 : ℝ) := by
  unfold finiteConstK2
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  nlinarith

/-- `CERT-FINITE-CONST-K2` (`C21`, anchor `j:finite:n123`):
`2 / 5 < 2 * √2 / 7 < 405 / 1000`. -/
theorem certFiniteConstK2 :
    (2 / 5 : ℝ) < finiteConstK2 ∧ finiteConstK2 < (405 / 1000 : ℝ) :=
  ⟨certFiniteConstK2_lower, certFiniteConstK2_upper⟩

/-- Strict comparison `K₂ = 2 * √2 / 7 < esseenConstant` (`j:finite:n123`). -/
theorem finiteConstK2_lt_esseenConstant : finiteConstK2 < esseenConstant :=
  certFiniteConstK2_upper.trans <| (by norm_num : (405 / 1000 : ℝ) < 4097 / 10000).trans
    certConstCE_lower

/-- Strict comparison `(2 / 5 : ℝ) < esseenConstant` (`j:finite:n123`). -/
theorem two_fifths_lt_esseenConstant : (2 / 5 : ℝ) < esseenConstant :=
  certFiniteConstK2_lower.trans finiteConstK2_lt_esseenConstant

/-- `CERT-FINITE-CONST-K3` (`C22`, lower bound): `2 / 5 < 59 * √3 / 250`. -/
theorem certFiniteConstK3_lower : (2 / 5 : ℝ) < finiteConstK3 := by
  unfold finiteConstK3
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith

/-- `CERT-FINITE-CONST-K3` (`C22`, upper bound): `59 * √3 / 250 < 409 / 1000`. -/
theorem certFiniteConstK3_upper : finiteConstK3 < (409 / 1000 : ℝ) := by
  unfold finiteConstK3
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith

/-- `CERT-FINITE-CONST-K3` (`C22`, anchors `j:finite:n123`, `j:finite:n4-localization`):
`2 / 5 < 59 * √3 / 250 < 409 / 1000`. -/
theorem certFiniteConstK3 :
    (2 / 5 : ℝ) < finiteConstK3 ∧ finiteConstK3 < (409 / 1000 : ℝ) :=
  ⟨certFiniteConstK3_lower, certFiniteConstK3_upper⟩

/-- Strict comparison `K₃ < 256 / 625` used in `j:finite:n4-localization` (`c₀ = 256 / 625`). -/
theorem finiteConstK3_lt_c0 : finiteConstK3 < (256 / 625 : ℝ) :=
  certFiniteConstK3_upper.trans (by norm_num)

/-- Strict comparison `K₃ < esseenConstant` (`j:finite:n123`). -/
theorem finiteConstK3_lt_esseenConstant : finiteConstK3 < esseenConstant :=
  certFiniteConstK3_upper.trans <| (by norm_num : (409 / 1000 : ℝ) < 4097 / 10000).trans
    certConstCE_lower

/-! ## `C23` and `C24`: Support-contraction shift polynomials at `n = 2` and `n = 3` -/

/-- `CERT-FINITE-N2-SUPPORT-SHIFT` (`C23`, anchor `j:finite:n123`):
exact positive-coefficient expansion of `P₂(6 + s) - 2`. -/
theorem certFiniteN2SupportShift (s : ℝ) :
    ((2 / 7 : ℝ) * (6 + s) ^ 3 - (67 / 56) * (6 + s) ^ 2 - (23 / 14) * (6 + s) - 1 / 8) - 2 =
      (2 / 7 : ℝ) * s ^ 3 + (221 / 56) * s ^ 2 + (104 / 7) * s + 373 / 56 := by
  ring

/-- Positivity corollary of `C23`: `P₂(r) > 2` for every `r ≥ 6`. -/
theorem certFiniteN2SupportShift_gt_two {r : ℝ} (hr : 6 ≤ r) :
    2 < (2 / 7 : ℝ) * r ^ 3 - (67 / 56) * r ^ 2 - (23 / 14) * r - 1 / 8 := by
  have hs : 0 ≤ r - 6 := by linarith
  have hid := certFiniteN2SupportShift (r - 6)
  have harg : 6 + (r - 6) = r := by ring
  rw [harg] at hid
  have hpos : 0 < (2 / 7 : ℝ) * (r - 6) ^ 3 + (221 / 56) * (r - 6) ^ 2 +
      (104 / 7) * (r - 6) + 373 / 56 := by positivity
  linarith

/-- `CERT-FINITE-N3-SUPPORT-SHIFT` (`C24`, anchor `j:finite:n123`):
exact positive-coefficient expansion of `P₃(6 + s) - 3`. -/
theorem certFiniteN3SupportShift (s : ℝ) :
    ((8 / 35 : ℝ) * (6 + s) ^ 3 - (4 / 5) * (6 + s) ^ 2 - (8 / 5) * (6 + s) - 1 / 8) - 3 =
      (8 / 35 : ℝ) * s ^ 3 + (116 / 35) * s ^ 2 + (472 / 35) * s + 2197 / 280 := by
  ring

/-- Positivity corollary of `C24`: `P₃(r) > 3` for every `r ≥ 6`. -/
theorem certFiniteN3SupportShift_gt_three {r : ℝ} (hr : 6 ≤ r) :
    3 < (8 / 35 : ℝ) * r ^ 3 - (4 / 5) * r ^ 2 - (8 / 5) * r - 1 / 8 := by
  have hs : 0 ≤ r - 6 := by linarith
  have hid := certFiniteN3SupportShift (r - 6)
  have harg : 6 + (r - 6) = r := by ring
  rw [harg] at hid
  have hpos : 0 < (8 / 35 : ℝ) * (r - 6) ^ 3 + (116 / 35) * (r - 6) ^ 2 +
      (472 / 35) * (r - 6) + 2197 / 280 := by positivity
  linarith

/-- Unconditional Cantelli-based `n = 2` support shift polynomial (`D₀ ≤ 11 / 20`,
`|λ β| ≤ D₀ ≤ 11 / 20`, `λ ≥ 2 / 7`, `F ≥ 2 / 7`, `√2 ≤ 71 / 50`), proving `Q₂(y) > 2`
for `|y| ≥ 6` across all `ρ ≥ 1` without invoking `Shevtsova 2013`. -/
theorem cantelliSupportShiftN2 (s : ℝ) :
    ((2 / 7 : ℝ) * (6 + s) ^ 3 - (19 / 20) * (6 + s) ^ 2 -
      ((71 / 50) * (2 / 5) + 33 / 20) * (6 + s) + 2 * (2 / 7) - 1 / 8) - 2 =
      (2 / 7 : ℝ) * s ^ 3 + (587 / 140) * s ^ 2 + (60337 / 3500) * s + 88569 / 7000 := by
  ring

/-- Unconditional Cantelli-based `n = 3` support shift polynomial (`D₀ ≤ 11 / 20`,
`|λ β| ≤ D₀ ≤ 11 / 20`, `λ ≥ 59 / 250`, `F ≥ 59 / 250`, `√3 ≤ 1733 / 1000`), proving
`Q₃(y) > 3` for `|y| ≥ 6` across all `ρ ≥ 1` without invoking `Shevtsova 2013`. -/
theorem cantelliSupportShiftN3 (s : ℝ) :
    ((59 / 250 : ℝ) * (6 + s) ^ 3 - (19 / 20) * (6 + s) ^ 2 -
      ((1733 / 1000) * (2 / 5) + 33 / 20) * (6 + s) + 3 * (59 / 250) - 1 / 8) - 3 =
      (59 / 250 : ℝ) * s ^ 3 + (1649 / 500) * s ^ 2 + (14681 / 1250) * s + 1499 / 5000 := by
  ring

/-! ## `C25`: Third-Hermite Gaussian derivative bound (`j:finite:n4-localization`) -/

/-- `CERT-FINITE-N4-GAUSS-CUBIC` (`C25`, anchor `j:finite:n4-localization`):
exact sum-of-squares decomposition on `[0, 3]`. -/
theorem certFiniteN4GaussCubic (t : ℝ) :
    (9 / 4 : ℝ) * (1 + t + (1 / 2) * t ^ 2 + (1 / 6) * t ^ 3) - t * (3 - t) ^ 2 =
      (3 / 4) * (7 * (t - 9 / 14) ^ 2 + 3 / 28) + (5 / 8) * t ^ 2 * (3 - t) := by
  ring

private theorem gaussCubicTailShift (s : ℝ) :
    (9 / 4 : ℝ) * (1 + (3 + s) + (1 / 2) * (3 + s) ^ 2 + (1 / 6) * (3 + s) ^ 3 +
      (1 / 24) * (3 + s) ^ 4) - (3 + s) * (3 - (3 + s)) ^ 2 =
      (3 / 32 : ℝ) * s ^ 4 + (1 / 2) * s ^ 3 + (105 / 16) * s ^ 2 + (117 / 4) * s + 1179 / 32 := by
  ring

private theorem gaussCubic_lt_nine_fourths_exp {t : ℝ} (ht : 0 ≤ t) :
    t * (3 - t) ^ 2 < (9 / 4 : ℝ) * Real.exp t := by
  rcases le_total t 3 with ht3 | ht3
  · have hid := certFiniteN4GaussCubic t
    have hnonneg : 0 ≤ (5 / 8 : ℝ) * t ^ 2 * (3 - t) :=
      mul_nonneg (by positivity) (by linarith)
    have hsq : 0 < (3 / 4 : ℝ) * (7 * (t - 9 / 14) ^ 2 + 3 / 28) := by positivity
    have hpoly : t * (3 - t) ^ 2 < (9 / 4 : ℝ) * (1 + t + (1 / 2) * t ^ 2 + (1 / 6) * t ^ 3) := by
      linarith
    have hexp :
        1 + t + (1 / 2) * t ^ 2 + (1 / 6) * t ^ 3 ≤ Real.exp t := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg ht 4)
      simp [Finset.sum_range_succ, Nat.factorial]
      linarith
    linarith
  · have hs : 0 ≤ t - 3 := by linarith
    have hid := gaussCubicTailShift (t - 3)
    have harg : 3 + (t - 3) = t := by ring
    rw [harg] at hid
    have hpos :
        0 < (3 / 32 : ℝ) * (t - 3) ^ 4 + (1 / 2) * (t - 3) ^ 3 +
          (105 / 16) * (t - 3) ^ 2 + (117 / 4) * (t - 3) + 1179 / 32 := by positivity
    have hpoly :
        t * (3 - t) ^ 2 <
          (9 / 4 : ℝ) * (1 + t + (1 / 2) * t ^ 2 + (1 / 6) * t ^ 3 + (1 / 24) * t ^ 4) := by
      linarith
    have hexp :
        1 + t + (1 / 2) * t ^ 2 + (1 / 6) * t ^ 3 + (1 / 24) * t ^ 4 ≤ Real.exp t := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg ht 5)
      simp [Finset.sum_range_succ, Nat.factorial]
      linarith
    linarith

/-- Global analytic consequence of `C25` (`j:finite:n4-localization`, line 2363):
`|x * (3 - x^2) * φ(x)| = |gaussianDensityD3 x| < 3 / 5` for every `x : ℝ`. -/
theorem abs_gaussianDensityD3_lt_three_fifths (x : ℝ) :
    |gaussianDensityD3 x| < (3 / 5 : ℝ) := by
  have hcubic := gaussCubic_lt_nine_fourths_exp (sq_nonneg x)
  have hphi0_pos : 0 < gaussianPDFReal 0 1 0 := certConstPhi0_lower.trans' (by norm_num)
  have hphi0_sq : gaussianPDFReal 0 1 0 ^ 2 < (4 / 25 : ℝ) := by
    have hhi := certConstPhi0_upper
    nlinarith
  have hd3_sq :
      gaussianDensityD3 x ^ 2 =
        (x ^ 2 * (3 - x ^ 2) ^ 2) * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-(x ^ 2)) := by
    unfold gaussianDensityD3
    rw [gaussianPDFReal_std_eq x]
    have hexp_sq : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-(x ^ 2)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc
      ((3 * x - x ^ 3) * (gaussianPDFReal 0 1 0 * Real.exp (-x ^ 2 / 2))) ^ 2 =
          (3 * x - x ^ 3) ^ 2 * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-x ^ 2 / 2) ^ 2 := by ring
      _ = (x ^ 2 * (3 - x ^ 2) ^ 2) * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-(x ^ 2)) := by
          rw [hexp_sq]
          ring
  have hprod :
      (x ^ 2 * (3 - x ^ 2) ^ 2) * gaussianPDFReal 0 1 0 ^ 2 <
        (9 / 4 : ℝ) * Real.exp (x ^ 2) * (4 / 25 : ℝ) := by
    have h1 :
        (x ^ 2 * (3 - x ^ 2) ^ 2) * gaussianPDFReal 0 1 0 ^ 2 ≤
          (9 / 4 : ℝ) * Real.exp (x ^ 2) * gaussianPDFReal 0 1 0 ^ 2 :=
      mul_le_mul_of_nonneg_right hcubic.le (sq_nonneg _)
    have h2 :
        (9 / 4 : ℝ) * Real.exp (x ^ 2) * gaussianPDFReal 0 1 0 ^ 2 <
          (9 / 4 : ℝ) * Real.exp (x ^ 2) * (4 / 25 : ℝ) :=
      mul_lt_mul_of_pos_left hphi0_sq (by positivity)
    exact lt_of_le_of_lt h1 h2
  have hfinal_sq : gaussianDensityD3 x ^ 2 < (3 / 5 : ℝ) ^ 2 := by
    rw [hd3_sq]
    have hexp_pos : 0 < Real.exp (-(x ^ 2)) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hprod hexp_pos
    have hcancel : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      x ^ 2 * (3 - x ^ 2) ^ 2 * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-(x ^ 2)) <
          9 / 4 * Real.exp (x ^ 2) * (4 / 25) * Real.exp (-(x ^ 2)) := hmul
      _ = (9 / 25 : ℝ) * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) := by ring
      _ = (3 / 5 : ℝ) ^ 2 := by rw [hcancel]; norm_num
  have habs_sq : |gaussianDensityD3 x| ^ 2 < (3 / 5 : ℝ) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (gaussianDensityD3 x)]

/-! ## `C26`, `C27`, and `C28`: Four-summand localization and reference-convexity certificates -/

private theorem n4B4Shift (s : ℝ) :
    -(-(4 + s) ^ 3 + (69 / 25 : ℝ) * (4 + s) ^ 2 + (963 / 500) * (4 + s) + 23 / 100) =
      s ^ 3 + (231 / 25 : ℝ) * s ^ 2 + (11997 / 500) * s + 5953 / 500 := by
  ring

/-- `CERT-FINITE-N4-B4-NEG` (`C26`, anchor `j:finite:n4-localization`):
`-R^3 + (69 / 25) * R^2 + (963 / 500) * R + 23 / 100 < 0` for all `R ≥ 4`. -/
theorem certFiniteN4B4Neg {R : ℝ} (hR : 4 ≤ R) :
    -R ^ 3 + (69 / 25 : ℝ) * R ^ 2 + (963 / 500) * R + 23 / 100 < 0 := by
  have hs : 0 ≤ R - 4 := by linarith
  have hid := n4B4Shift (R - 4)
  have harg : 4 + (R - 4) = R := by ring
  rw [harg] at hid
  have hpos : 0 < (R - 4) ^ 3 + (231 / 25 : ℝ) * (R - 4) ^ 2 +
      (11997 / 500) * (R - 4) + 5953 / 500 := by positivity
  linarith

private theorem n4InewShift (s : ℝ) :
    -(-(643 / 1875 : ℝ) * (101 / 25 + s) ^ 3 + (17664 / 15625) * (101 / 25 + s) ^ 2 +
      (77257 / 78125) * (101 / 25 + s) + 7541 / 46875) =
      (643 / 1875 : ℝ) * s ^ 3 + (47279 / 15625) * s ^ 2 +
        (520966 / 78125) * s + 51557 / 9765625 := by
  ring

/-- `CERT-FINITE-N4-INEW-NEG` (`C27`, anchor `j:finite:n4-localization`):
`-(643 / 1875) * R^3 + (17664 / 15625) * R^2 + (77257 / 78125) * R + 7541 / 46875 < 0`
for all `R ≥ 101 / 25`. -/
theorem certFiniteN4InewNeg {R : ℝ} (hR : (101 / 25 : ℝ) ≤ R) :
    -(643 / 1875 : ℝ) * R ^ 3 + (17664 / 15625) * R ^ 2 +
      (77257 / 78125) * R + 7541 / 46875 < 0 := by
  have hs : 0 ≤ R - 101 / 25 := by linarith
  have hid := n4InewShift (R - 101 / 25)
  have harg : (101 / 25 : ℝ) + (R - 101 / 25) = R := by ring
  rw [harg] at hid
  have hpos :
      0 < (643 / 1875 : ℝ) * (R - 101 / 25) ^ 3 + (47279 / 15625) * (R - 101 / 25) ^ 2 +
        (520966 / 78125) * (R - 101 / 25) + 51557 / 9765625 := by positivity
  linarith

/-- `CERT-FINITE-N4-REF-CONVEX` (`C28`, anchor `j:finite:n4low`):
`0 < 9 + 9 * b^2 + 15 * b^4 - b^6` for every `b ∈ [-1, 1]`. -/
theorem certFiniteN4RefConvex {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 9 + 9 * b ^ 2 + 15 * b ^ 4 - b ^ 6 := by
  rcases hb with ⟨hlo, hhi⟩
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hid : 9 + 9 * b ^ 2 + 15 * b ^ 4 - b ^ 6 =
      9 + 9 * b ^ 2 + 14 * b ^ 4 + b ^ 4 * (1 - b ^ 2) := by ring
  rw [hid]
  have h1 : 0 ≤ b ^ 4 * (1 - b ^ 2) := mul_nonneg (by positivity) (by linarith)
  have h2 : 0 < 9 + 9 * b ^ 2 + 14 * b ^ 4 := by positivity
  linarith

/-! ## `C30` and `C31`: Weighted floor-transfer exclusions on `P₅₂` and `P₅₃` -/

/-- `CERT-FINITE-WEIGHTED-EXCL-P52` (`C30`, anchor `j:finite:numerical539`):
strict exclusion on panel `P₅₂` at `n = 30` (`d = 3 / 10`). -/
theorem certFiniteWeightedExclP52 :
    (0 : ℝ) < (7847805104100519682136399387 / 31250000000000000000000000000 : ℝ) - 251 / 1000 ∧
      (25 * (3 / 10 : ℝ) / 30) < 251 / 1000 := by
  norm_num

/-- `CERT-FINITE-WEIGHTED-EXCL-P53` (`C31`, anchor `j:finite:numerical539`):
strict exclusion on panel `P₅₃` across `27 ≤ n ≤ 30` (`d = 5 / 16`). -/
theorem certFiniteWeightedExclP53 :
    (0 : ℝ) < (237670576954588124881690851387 / 781250000000000000000000000000 : ℝ) - 38 / 125 ∧
      (25 * (5 / 16 : ℝ) / 27) < 38 / 125 := by
  norm_num

end BerryEsseen
