module

public import BerryEsseen.Probability.CantelliBound
public import BerryEsseen.Probability.CompactAttainment

/-!
# Unconditional Optimizer Support Contraction at `n = 2` and `n = 3`

This module proves the optimizer support contraction `supp P ⊂ (-6, 6)` at `n = 2` and
`n = 3` from `j:finite:n123` (`j:finite:n23-contact`), **without invoking the external
affine Berry–Esseen inequality `Shevtsova 2013` (`j:finite:n23-affine`)**:

For any positive closed-CDF maximizing pair `(P, H)` attaining `optimalConstant n`:
- `D₀ = rawSumCDF P n H - gaussianCDF (H / √n)` satisfies `D₀ ≤ 11 / 20` for all `ρ ≥ 1`
  by the universal Cantelli–Gaussian bound `closedCDF_sub_gaussianCDF_lt_271_div_500`;
- `λ = optimalConstant n / √n = D₀ / ρ` and `|signedSecondMoment P| ≤ 1 ≤ ρ` give
  `|λ * signedSecondMoment P| ≤ D₀ ≤ 11 / 20`;
- `F = rawSumCDF P n H ≥ D₀ ≥ λ`;
- `|z * gaussianPDFReal 0 1 z| < 1 / 4` and `gaussianPDFReal 0 1 z < 2 / 5`.

Inserting these bounds into `contactMajorant_scaled` and applying the exact positive-coefficient
shifts `cantelliSupportShiftN2` (`n = 2`, `C₂ > K₂ = 2√2 / 7`) and `cantelliSupportShiftN3`
(`n = 3`, `C₃ > K₃ = 59√3 / 250`) yields `n * contactMajorant n ... y > n` for all `|y| ≥ 6`,
contradicting `rawSumCDF P (n - 1) (H - y) ≤ 1` on `(P : Measure ℝ).support`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Uniform first-Hermite Gaussian bound `|z * φ(z)| < 1 / 4` for all `z : ℝ`
(`j:finite:n123`, line 2269). -/
theorem abs_mul_gaussianPDFReal_lt_one_quarter (z : ℝ) :
    |z * gaussianPDFReal 0 1 z| < (1 / 4 : ℝ) := by
  have hsos :
      (4 / 25 : ℝ) * z ^ 2 <
        (1 / 16 : ℝ) * (1 + z ^ 2 + (1 / 2) * z ^ 4 + (1 / 6) * z ^ 6) := by
    have hid :
        (1 / 16 : ℝ) * (1 + z ^ 2 + (1 / 2) * z ^ 4 + (1 / 6) * z ^ 6) - (4 / 25) * z ^ 2 =
          (1 / 96 : ℝ) * z ^ 2 * (z ^ 2 - 6 / 5) ^ 2 +
            (9 / 160) * (z ^ 2 - 1) ^ 2 + 1 / 160 := by
      ring
    have hnn1 : 0 ≤ (1 / 96 : ℝ) * z ^ 2 * (z ^ 2 - 6 / 5) ^ 2 := by positivity
    have hnn2 : 0 ≤ (9 / 160 : ℝ) * (z ^ 2 - 1) ^ 2 := by positivity
    linarith
  have hexp :
      1 + z ^ 2 + (1 / 2) * z ^ 4 + (1 / 6) * z ^ 6 ≤ Real.exp (z ^ 2) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (sq_nonneg z) 4)
    simp [Finset.sum_range_succ, Nat.factorial]
    ring_nf
    exact le_rfl
  have hlt_exp : (4 / 25 : ℝ) * z ^ 2 < (1 / 16 : ℝ) * Real.exp (z ^ 2) :=
    lt_of_lt_of_le hsos (mul_le_mul_of_nonneg_left hexp (by norm_num))
  have hphi0_sq : gaussianPDFReal 0 1 0 ^ 2 ≤ (4 / 25 : ℝ) := by
    have hhi := certConstPhi0_upper.le
    have hnn := gaussianPDFReal_nonneg 0 1 0
    nlinarith
  have hsq_eq :
      (z * gaussianPDFReal 0 1 z) ^ 2 =
        (gaussianPDFReal 0 1 0 ^ 2 * z ^ 2) * Real.exp (-(z ^ 2)) := by
    rw [gaussianPDFReal_std_eq z]
    have hexp_sq : Real.exp (-z ^ 2 / 2) ^ 2 = Real.exp (-(z ^ 2)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc
      (z * (gaussianPDFReal 0 1 0 * Real.exp (-z ^ 2 / 2))) ^ 2 =
          (gaussianPDFReal 0 1 0 ^ 2 * z ^ 2) * Real.exp (-z ^ 2 / 2) ^ 2 := by ring
      _ = (gaussianPDFReal 0 1 0 ^ 2 * z ^ 2) * Real.exp (-(z ^ 2)) := by rw [hexp_sq]
  have hcancel : Real.exp (z ^ 2) * Real.exp (-(z ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq_lt : (z * gaussianPDFReal 0 1 z) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [hsq_eq]
    have h1 : gaussianPDFReal 0 1 0 ^ 2 * z ^ 2 ≤ (4 / 25 : ℝ) * z ^ 2 :=
      mul_le_mul_of_nonneg_right hphi0_sq (sq_nonneg z)
    have h2 : gaussianPDFReal 0 1 0 ^ 2 * z ^ 2 < (1 / 16 : ℝ) * Real.exp (z ^ 2) :=
      lt_of_le_of_lt h1 hlt_exp
    have hmul := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-(z ^ 2)))
    calc
      gaussianPDFReal 0 1 0 ^ 2 * z ^ 2 * Real.exp (-(z ^ 2)) <
          (1 / 16 : ℝ) * Real.exp (z ^ 2) * Real.exp (-(z ^ 2)) := hmul
      _ = (1 / 16 : ℝ) * (Real.exp (z ^ 2) * Real.exp (-(z ^ 2))) := by ring
      _ = (1 / 4 : ℝ) ^ 2 := by rw [hcancel]; norm_num
  have habs_sq : |z * gaussianPDFReal 0 1 z| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (z * gaussianPDFReal 0 1 z)]

private theorem gaussianPDFReal_lt_two_fifths (z : ℝ) :
    gaussianPDFReal 0 1 z < (2 / 5 : ℝ) := by
  rw [gaussianPDFReal_std_eq z]
  have hexp : Real.exp (-z ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
  have h1 : gaussianPDFReal 0 1 0 * Real.exp (-z ^ 2 / 2) ≤ gaussianPDFReal 0 1 0 * 1 :=
    mul_le_mul_of_nonneg_left hexp (gaussianPDFReal_nonneg 0 1 0)
  linarith [certConstPhi0_upper]

/-- Shared Cantelli–Gaussian contact lower bound on `n * contactMajorant` for `n ≥ 1`. -/
private theorem n_mul_contactMajorant_lower_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {H lamLo sqrtnHi y : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hlam_nn : 0 ≤ lamLo)
    (hlam : lamLo ≤ optimalConstant n / Real.sqrt (n : ℝ))
    (hsqrtn : Real.sqrt (n : ℝ) ≤ sqrtnHi) :
    lamLo * |y| ^ 3 - (19 / 20 : ℝ) * |y| ^ 2 -
        (sqrtnHi * (2 / 5) + 33 / 20) * |y| + (n : ℝ) * lamLo - 1 / 8 ≤
      (n : ℝ) * contactMajorant n H (optimalConstant n) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (rawSumCDF P n H) y := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have hρ_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  let z : ℝ := H / Real.sqrt (n : ℝ)
  let F : ℝ := rawSumCDF P n H
  let D0 : ℝ := F - gaussianCDF z
  let lam : ℝ := optimalConstant n / Real.sqrt (n : ℝ)
  have hc_rel : optimalConstant n * thirdAbsoluteMoment P = Real.sqrt (n : ℝ) * D0 := by
    have hm := (div_mul_eq_mul_div (Real.sqrt (n : ℝ)) (thirdAbsoluteMoment P) D0).symm.trans hmax
    rw [div_eq_iff hρ_pos.ne'] at hm
    simpa [D0, F, z, mul_comm] using hm.symm
  have hscaled := contactMajorant_scaled n hn H (optimalConstant n) (thirdAbsoluteMoment P)
    (signedSecondMoment P) F y hc_rel
  have hD0_eq : D0 = lam * thirdAbsoluteMoment P := by
    dsimp [lam]
    rw [div_mul_eq_mul_div, hc_rel, mul_div_cancel_left₀ _ hsqrtn_pos.ne']
  have hD0_le : D0 ≤ (11 / 20 : ℝ) := by
    have hraw : F = closedCDF (normalizedSumLaw P n) z :=
      (closedCDF_normalizedSumLaw_raw P n hn H).symm
    have hcant := closedCDF_sub_gaussianCDF_lt_271_div_500 (normalizedSumLaw P n)
      (integrable_id_normalizedSumLaw hP n)
      (integrable_sq_normalizedSumLaw hP n)
      (integral_id_normalizedSumLaw hP n)
      (integral_sq_normalizedSumLaw hP n hn).le z
    dsimp [D0]
    rw [hraw]
    linarith
  have hlam_nn' : 0 ≤ lam := hlam_nn.trans hlam
  have hD0_ge_lam : lamLo ≤ D0 := by
    rw [hD0_eq]
    calc
      lamLo = lamLo * 1 := (mul_one _).symm
      _ ≤ lam * thirdAbsoluteMoment P := mul_le_mul hlam hρ1 zero_le_one hlam_nn'
  have hF_ge : lamLo ≤ F := by
    have hg0 : 0 ≤ gaussianCDF z := gaussianCDF_nonneg z
    dsimp [D0] at hD0_ge_lam
    linarith
  have hbeta : |signedSecondMoment P| ≤ 1 := hP.abs_signedSecondMoment_le_one
  have hlam_beta : |lam * signedSecondMoment P| ≤ (11 / 20 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hlam_nn']
    calc
      lam * |signedSecondMoment P| ≤ lam * 1 :=
        mul_le_mul_of_nonneg_left hbeta hlam_nn'
      _ ≤ lam * thirdAbsoluteMoment P :=
        mul_le_mul_of_nonneg_left hρ1 hlam_nn'
      _ = D0 := hD0_eq.symm
      _ ≤ 11 / 20 := hD0_le
  have hzphi : |z * gaussianPDFReal 0 1 z| < (1 / 4 : ℝ) :=
    abs_mul_gaussianPDFReal_lt_one_quarter z
  have hzphi_bounds := abs_lt.mp hzphi
  have hphi_lt : gaussianPDFReal 0 1 z < (2 / 5 : ℝ) := gaussianPDFReal_lt_two_fifths z
  have hphi_nn : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg 0 1 z
  have hcube : lamLo * |y| ^ 3 ≤ lam * |y| ^ 3 :=
    mul_le_mul_of_nonneg_right hlam (by positivity)
  have hquad :
      (z * gaussianPDFReal 0 1 z + 3 * D0) / 2 * y ^ 2 ≤ (19 / 20 : ℝ) * |y| ^ 2 := by
    rw [sq_abs]
    have hcoef : (z * gaussianPDFReal 0 1 z + 3 * D0) / 2 ≤ 19 / 20 := by
      linarith [hzphi_bounds.2, hD0_le]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg y)
  have hlin_abs :
      (Real.sqrt (n : ℝ) * gaussianPDFReal 0 1 z + 3 * lam * signedSecondMoment P) * y ≤
        (sqrtnHi * (2 / 5) + 33 / 20) * |y| := by
    have h1 :
        (Real.sqrt (n : ℝ) * gaussianPDFReal 0 1 z + 3 * lam * signedSecondMoment P) * y ≤
          |(Real.sqrt (n : ℝ) * gaussianPDFReal 0 1 z + 3 * lam * signedSecondMoment P) * y| :=
      le_abs_self _
    rw [abs_mul] at h1
    have h2 :
        |Real.sqrt (n : ℝ) * gaussianPDFReal 0 1 z + 3 * lam * signedSecondMoment P| ≤
          sqrtnHi * (2 / 5) + 33 / 20 := by
      have htri := abs_add_le (Real.sqrt (n : ℝ) * gaussianPDFReal 0 1 z)
        (3 * (lam * signedSecondMoment P))
      have ha1 : |Real.sqrt (n : ℝ) * gaussianPDFReal 0 1 z| ≤ sqrtnHi * (2 / 5) := by
        rw [abs_of_nonneg (mul_nonneg hsqrtn_pos.le hphi_nn)]
        exact mul_le_mul hsqrtn hphi_lt.le hphi_nn (hsqrtn_pos.le.trans hsqrtn)
      have ha2 : |3 * (lam * signedSecondMoment P)| ≤ 33 / 20 := by
        rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
        linarith
      have heq3 : 3 * lam * signedSecondMoment P = 3 * (lam * signedSecondMoment P) := by ring
      rw [heq3]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg y))
  have hconst_nF : (n : ℝ) * lamLo ≤ (n : ℝ) * F :=
    mul_le_mul_of_nonneg_left hF_ge hnR.le
  have hconst_tail : (-1 / 8 : ℝ) ≤ (z * gaussianPDFReal 0 1 z + D0) / 2 := by
    have hD0_nn : 0 ≤ D0 := hlam_nn.trans hD0_ge_lam
    linarith [hzphi_bounds.1]
  rw [hscaled]
  change _ ≤ lam * |y| ^ 3 - (z * gaussianPDFReal 0 1 z + 3 * D0) / 2 * y ^ 2 -
    (Real.sqrt (n : ℝ) * gaussianPDFReal 0 1 z + 3 * lam * signedSecondMoment P) * y +
    (n : ℝ) * F + (z * gaussianPDFReal 0 1 z + D0) / 2
  linarith

/-- Unconditional two-summand optimizer support contraction (`j:finite:n123`, lines 2254–2277):
if `finiteConstK2 < optimalConstant 2` (`2√2 / 7 < C₂`) and `(P, H)` attains `optimalConstant 2`,
then every `y ∈ (P : Measure ℝ).support` satisfies `|y| < 6` (with zero `Shevtsova 2013` input). -/
theorem support_abs_lt_six_of_attains_two
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (H : ℝ)
    (hK2 : finiteConstK2 < optimalConstant 2)
    (hmax : Real.sqrt (2 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 2 H - gaussianCDF (H / Real.sqrt (2 : ℝ))) = optimalConstant 2)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < 6 := by
  by_contra hge
  have hr : 6 ≤ |y| := le_of_not_gt hge
  have hsqrt2_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hlam : (2 / 7 : ℝ) ≤ optimalConstant 2 / Real.sqrt (2 : ℝ) := by
    rw [le_div_iff₀ hsqrt2_pos]
    unfold finiteConstK2 at hK2
    linarith
  have hsqrt2_hi : Real.sqrt (2 : ℝ) ≤ 71 / 50 := by
    have hsq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hlb := n_mul_contactMajorant_lower_of_attains hP (by decide : 0 < 2)
    (y := y) hmax (by norm_num) hlam hsqrt2_hi
  have hs : 0 ≤ |y| - 6 := by linarith
  have hshift := cantelliSupportShiftN2 (|y| - 6)
  have harg : 6 + (|y| - 6) = |y| := by ring
  rw [harg] at hshift
  have hpos :
      0 < (2 / 7 : ℝ) * (|y| - 6) ^ 3 + (587 / 140) * (|y| - 6) ^ 2 +
        (60337 / 3500) * (|y| - 6) + 88569 / 7000 := by positivity
  have hmaj_eq := (contactMajorant_spec_of_attains hP 2 (by decide) H hmax).2 y hy
  have hcdf_le : rawSumCDF P 1 (H - y) ≤ 1 := rawSumCDF_le_one P 1 (H - y)
  rw [Nat.cast_ofNat] at hlb
  rw [← hmaj_eq] at hlb
  linarith

/-- Unconditional three-summand optimizer support contraction (`j:finite:n123`, lines 2254–2277):
if `finiteConstK3 < optimalConstant 3` (`59√3 / 250 < C₃`) and `(P, H)` attains `optimalConstant 3`,
then every `y ∈ (P : Measure ℝ).support` satisfies `|y| < 6` (with zero `Shevtsova 2013` input). -/
theorem support_abs_lt_six_of_attains_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (H : ℝ)
    (hK3 : finiteConstK3 < optimalConstant 3)
    (hmax : Real.sqrt (3 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 3 H - gaussianCDF (H / Real.sqrt (3 : ℝ))) = optimalConstant 3)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < 6 := by
  by_contra hge
  have hr : 6 ≤ |y| := le_of_not_gt hge
  have hsqrt3_pos : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hlam : (59 / 250 : ℝ) ≤ optimalConstant 3 / Real.sqrt (3 : ℝ) := by
    rw [le_div_iff₀ hsqrt3_pos]
    unfold finiteConstK3 at hK3
    linarith
  have hsqrt3_hi : Real.sqrt (3 : ℝ) ≤ 1733 / 1000 := by
    have hsq : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hlb := n_mul_contactMajorant_lower_of_attains hP (by decide : 0 < 3)
    (y := y) hmax (by norm_num) hlam hsqrt3_hi
  have hs : 0 ≤ |y| - 6 := by linarith
  have hshift := cantelliSupportShiftN3 (|y| - 6)
  have harg : 6 + (|y| - 6) = |y| := by ring
  rw [harg] at hshift
  have hpos :
      0 < (59 / 250 : ℝ) * (|y| - 6) ^ 3 + (1649 / 500) * (|y| - 6) ^ 2 +
        (14681 / 1250) * (|y| - 6) + 1499 / 5000 := by positivity
  have hmaj_eq := (contactMajorant_spec_of_attains hP 3 (by decide) H hmax).2 y hy
  have hcdf_le : rawSumCDF P 2 (H - y) ≤ 1 := rawSumCDF_le_one P 2 (H - y)
  rw [Nat.cast_ofNat] at hlb
  rw [← hmaj_eq] at hlb
  linarith

end BerryEsseen
