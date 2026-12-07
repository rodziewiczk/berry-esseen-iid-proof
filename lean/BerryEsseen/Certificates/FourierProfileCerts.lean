module

public import BerryEsseen.Analysis.FourierClosedRouteDefinitions
public import BerryEsseen.Certificates.FourierAndPearsonCerts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scalar Cosine, Modulus-Profile Jump, and Cotangent-Surplus Certificates (`C12`–`C16`)

This module discharges the five Wave-2 polynomial and trigonometric-enclosure certificates
for the compatible modulus profile (`j:fourier:scalar-cosine`, `j:fourier:profile`) and
the Prawitz cotangent-surplus rational majorant (`j:fourier:quadrature`):

- **`C12` (`CERT-FOURIER-COSINE-Q13-MAIN`, `[0, 5]`) & `C13` (`CERT-FOURIER-COSINE-Q13-TAIL`,
  `[5, 625/124]`):**
  `(2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x` across `[0, 5]`, `[5, 625 / 124]`,
  and `[0, 625 / 124]` (in fact strictly on `(-∞, 7045 / 751]`, proved by an exact rational
  linear-root extraction and sum-of-squares decomposition around `x = 4`).
- **Alternating Taylor bounds for `Real.cos` and `Real.sin`:**
  proved from first principles by induction on the truncation order via `HasDerivAt` and
  mean-value monotonicity on `[0, ∞)`, supplying `Real.cos x ≤ fourierProfileCosPoly16 x`
  for all `x : ℝ` and exact rational enclosures of `Real.cos 4` and `Real.sin 4`.
- **`C14` (`CERT-FOURIER-PROFILE-JUMP4`):**
  both the polynomial certificate `0 < fourierProfileJump4Poly x` on `[3999 / 1000, 4]`
  and the exact trigonometric slope-jump inequality
  `0 < 258 * Real.sin 4 + 119 * (1 - Real.cos 4)`, together with
  `fourierProfileA0 ∈ Set.Ioc (0 : ℝ) 1` and `4 ≤ 6 + (4^2 - 6) * Real.cos 4 - 4 * 4 * Real.sin 4`.
- **`C15` (`CERT-FOURIER-COT-DENOM-POS`) & `C16` (`CERT-FOURIER-COT-NUM-POS`):**
  strict positivity of `1 - x^2/6 + x^4/120 - x^6/5040` and `1/3 - x^2/30 + x^4/840`
  on `Set.Icc (0 : ℝ) (6 / 5)`.
-/

@[expose] public section

noncomputable section

open Set

namespace BerryEsseen

/-! ## 1. Alternating Taylor polynomials and bounds for `Real.cos` and `Real.sin` -/

/-- Even-order Maclaurin partial sum `∑_{j=0}^m (-1)^j x^{2j} / (2j)!` of `Real.cos x`. -/
def fourierProfileCosTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)

/-- Odd-order Maclaurin partial sum `∑_{j=0}^m (-1)^j x^{2j+1} / (2j+1)!` of `Real.sin x`. -/
def fourierProfileSinTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

/-- Explicit degree-16 Maclaurin polynomial `P_{16}(x)` bounding `Real.cos x` from above
(`sections/fourier.tex`, line 1881). -/
def fourierProfileCosPoly16 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
    x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 +
    x ^ 16 / 20922789888000

private theorem fourierProfileCosTaylor_neg (m : ℕ) (x : ℝ) :
    fourierProfileCosTaylor m (-x) = fourierProfileCosTaylor m x := by
  unfold fourierProfileCosTaylor
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_mul, neg_sq, ← pow_mul]

private theorem fourierProfileCosTaylor_zero_right (m : ℕ) :
    fourierProfileCosTaylor m 0 = 1 := by
  unfold fourierProfileCosTaylor
  rw [Finset.sum_range_succ']
  simp

private theorem fourierProfileSinTaylor_zero_right (m : ℕ) :
    fourierProfileSinTaylor m 0 = 0 := by
  unfold fourierProfileSinTaylor
  refine Finset.sum_eq_zero fun j _ => ?_
  simp

private theorem hasDerivAt_fourierProfileSinTaylor (m : ℕ) (x : ℝ) :
    HasDerivAt (fourierProfileSinTaylor m) (fourierProfileCosTaylor m x) x := by
  unfold fourierProfileSinTaylor fourierProfileCosTaylor
  have hterm : ∀ j : ℕ, HasDerivAt
      (fun t : ℝ => (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      ((-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)) x := by
    intro j
    have hp := (((hasDerivAt_id' x).pow (2 * j + 1)).const_mul ((-1 : ℝ) ^ j)).div_const
      ((2 * j + 1).factorial : ℝ)
    convert hp using 1
    simp only [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  exact HasDerivAt.fun_sum fun j _ => hterm j

private theorem hasDerivAt_fourierProfileCosTaylor_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (fourierProfileCosTaylor (m + 1)) (-fourierProfileSinTaylor m x) x := by
  have hfun : fourierProfileCosTaylor (m + 1) =
      fun t : ℝ =>
        (∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (j + 1) * t ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ)) + 1 := by
    funext t
    unfold fourierProfileCosTaylor
    rw [Finset.sum_range_succ']
    simp
  rw [hfun]
  have hterm : ∀ j : ℕ, HasDerivAt
      (fun t : ℝ => (-1 : ℝ) ^ (j + 1) * t ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
      (-((-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) x := by
    intro j
    have heq : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [heq]
    have hp := (((hasDerivAt_id' x).pow ((2 * j + 1) + 1)).const_mul ((-1 : ℝ) ^ (j + 1))).div_const
      (((2 * j + 1) + 1).factorial : ℝ)
    convert hp using 1
    simp only [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne : (((2 * j + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  convert (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (m + 1)) => hterm j).add_const (1 : ℝ)
    using 1
  unfold fourierProfileSinTaylor
  rw [← Finset.sum_neg_distrib]

private theorem nonneg_of_hasDerivAt_nonneg_on_Ici {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hdiff_all : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have hcont : ContinuousOn f (Ici 0) := hdiff_all.continuous.continuousOn
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) := hdiff_all.differentiableOn
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hcont hdiff fun t ht => ?_
    rw [(hd t).deriv]
    exact hpos t (interior_subset ht)
  have h0 : (0 : ℝ) ∈ Ici 0 := le_rfl
  simpa [hf0] using hmono h0 hx hx

private theorem fourierProfileTaylor_cycle (k : ℕ) :
    (∀ x : ℝ, Real.cos x ≤ fourierProfileCosTaylor (2 * k) x) ∧
    (∀ x : ℝ, 0 ≤ x → Real.sin x ≤ fourierProfileSinTaylor (2 * k) x) ∧
    (∀ x : ℝ, fourierProfileCosTaylor (2 * k + 1) x ≤ Real.cos x) ∧
    (∀ x : ℝ, 0 ≤ x → fourierProfileSinTaylor (2 * k + 1) x ≤ Real.sin x) := by
  induction k with
  | zero =>
    have hcos0 : ∀ x : ℝ, Real.cos x ≤ fourierProfileCosTaylor 0 x := by
      intro x
      unfold fourierProfileCosTaylor
      simpa using Real.cos_le_one x
    have hsin0 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ fourierProfileSinTaylor 0 x := by
      intro x hx
      have h := nonneg_of_hasDerivAt_nonneg_on_Ici
        (f := fun t => fourierProfileSinTaylor 0 t - Real.sin t)
        (f' := fun t => fourierProfileCosTaylor 0 t - Real.cos t)
        (by simp [fourierProfileSinTaylor_zero_right])
        (fun t => (hasDerivAt_fourierProfileSinTaylor 0 t).sub (Real.hasDerivAt_sin t))
        (fun t _ => sub_nonneg.mpr (hcos0 t)) hx
      linarith
    have hcos1_pos : ∀ x : ℝ, 0 ≤ x → fourierProfileCosTaylor 1 x ≤ Real.cos x := by
      intro x hx
      have h := nonneg_of_hasDerivAt_nonneg_on_Ici
        (f := fun t => Real.cos t - fourierProfileCosTaylor 1 t)
        (f' := fun t => fourierProfileSinTaylor 0 t - Real.sin t)
        (by simp [fourierProfileCosTaylor_zero_right])
        (fun t => by
          convert (Real.hasDerivAt_cos t).sub (hasDerivAt_fourierProfileCosTaylor_succ 0 t) using 1
          ring)
        (fun t ht => sub_nonneg.mpr (hsin0 t ht)) hx
      linarith
    have hcos1 : ∀ x : ℝ, fourierProfileCosTaylor 1 x ≤ Real.cos x := by
      intro x
      rcases le_or_gt 0 x with hx | hx
      · exact hcos1_pos x hx
      · rw [← Real.cos_neg, ← fourierProfileCosTaylor_neg]
        exact hcos1_pos (-x) (by linarith)
    have hsin1 : ∀ x : ℝ, 0 ≤ x → fourierProfileSinTaylor 1 x ≤ Real.sin x := by
      intro x hx
      have h := nonneg_of_hasDerivAt_nonneg_on_Ici
        (f := fun t => Real.sin t - fourierProfileSinTaylor 1 t)
        (f' := fun t => Real.cos t - fourierProfileCosTaylor 1 t)
        (by simp [fourierProfileSinTaylor_zero_right])
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_fourierProfileSinTaylor 1 t))
        (fun t _ => sub_nonneg.mpr (hcos1 t)) hx
      linarith
    exact ⟨hcos0, hsin0, hcos1, hsin1⟩
  | succ k ih =>
    obtain ⟨_, _, _, hsin_prev⟩ := ih
    have hcos_even_pos : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ fourierProfileCosTaylor (2 * (k + 1)) x := by
      intro x hx
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx]
      have h := nonneg_of_hasDerivAt_nonneg_on_Ici
        (f := fun t => fourierProfileCosTaylor ((2 * k + 1) + 1) t - Real.cos t)
        (f' := fun t => Real.sin t - fourierProfileSinTaylor (2 * k + 1) t)
        (by simp [fourierProfileCosTaylor_zero_right])
        (fun t => by
          convert (hasDerivAt_fourierProfileCosTaylor_succ (2 * k + 1) t).sub
            (Real.hasDerivAt_cos t) using 1
          ring)
        (fun t ht => sub_nonneg.mpr (hsin_prev t ht)) hx
      linarith
    have hcos_even : ∀ x : ℝ, Real.cos x ≤ fourierProfileCosTaylor (2 * (k + 1)) x := by
      intro x
      rcases le_or_gt 0 x with hx | hx
      · exact hcos_even_pos x hx
      · rw [← Real.cos_neg, ← fourierProfileCosTaylor_neg]
        exact hcos_even_pos (-x) (by linarith)
    have hsin_even : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ fourierProfileSinTaylor (2 * (k + 1)) x := by
      intro x hx
      have h := nonneg_of_hasDerivAt_nonneg_on_Ici
        (f := fun t => fourierProfileSinTaylor (2 * (k + 1)) t - Real.sin t)
        (f' := fun t => fourierProfileCosTaylor (2 * (k + 1)) t - Real.cos t)
        (by simp [fourierProfileSinTaylor_zero_right])
        (fun t => (hasDerivAt_fourierProfileSinTaylor (2 * (k + 1)) t).sub (Real.hasDerivAt_sin t))
        (fun t _ => sub_nonneg.mpr (hcos_even t)) hx
      linarith
    have hcos_odd_pos :
        ∀ x : ℝ, 0 ≤ x → fourierProfileCosTaylor (2 * (k + 1) + 1) x ≤ Real.cos x := by
      intro x hx
      have h := nonneg_of_hasDerivAt_nonneg_on_Ici
        (f := fun t => Real.cos t - fourierProfileCosTaylor (2 * (k + 1) + 1) t)
        (f' := fun t => fourierProfileSinTaylor (2 * (k + 1)) t - Real.sin t)
        (by simp [fourierProfileCosTaylor_zero_right])
        (fun t => by
          convert (Real.hasDerivAt_cos t).sub
            (hasDerivAt_fourierProfileCosTaylor_succ (2 * (k + 1)) t) using 1
          ring)
        (fun t ht => sub_nonneg.mpr (hsin_even t ht)) hx
      linarith
    have hcos_odd : ∀ x : ℝ, fourierProfileCosTaylor (2 * (k + 1) + 1) x ≤ Real.cos x := by
      intro x
      rcases le_or_gt 0 x with hx | hx
      · exact hcos_odd_pos x hx
      · rw [← Real.cos_neg, ← fourierProfileCosTaylor_neg]
        exact hcos_odd_pos (-x) (by linarith)
    have hsin_odd :
        ∀ x : ℝ, 0 ≤ x → fourierProfileSinTaylor (2 * (k + 1) + 1) x ≤ Real.sin x := by
      intro x hx
      have h := nonneg_of_hasDerivAt_nonneg_on_Ici
        (f := fun t => Real.sin t - fourierProfileSinTaylor (2 * (k + 1) + 1) t)
        (f' := fun t => Real.cos t - fourierProfileCosTaylor (2 * (k + 1) + 1) t)
        (by simp [fourierProfileSinTaylor_zero_right])
        (fun t => (Real.hasDerivAt_sin t).sub
          (hasDerivAt_fourierProfileSinTaylor (2 * (k + 1) + 1) t))
        (fun t _ => sub_nonneg.mpr (hcos_odd t)) hx
      linarith
    exact ⟨hcos_even, hsin_even, hcos_odd, hsin_odd⟩

/-- Even alternating Maclaurin upper bound on `Real.cos x` (`m = 2 k`, valid for all `x : ℝ`). -/
theorem cos_le_fourierProfileCosTaylor_even (k : ℕ) (x : ℝ) :
    Real.cos x ≤ fourierProfileCosTaylor (2 * k) x :=
  (fourierProfileTaylor_cycle k).1 x

/-- Odd alternating Maclaurin lower bound on `Real.cos x` (`m = 2 k + 1`, valid for all `x : ℝ`). -/
theorem fourierProfileCosTaylor_odd_le_cos (k : ℕ) (x : ℝ) :
    fourierProfileCosTaylor (2 * k + 1) x ≤ Real.cos x :=
  (fourierProfileTaylor_cycle k).2.2.1 x

/-- Even alternating Maclaurin upper bound on `Real.sin x` (`m = 2 k`, valid for `0 ≤ x`). -/
theorem sin_le_fourierProfileSinTaylor_even (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ fourierProfileSinTaylor (2 * k) x :=
  (fourierProfileTaylor_cycle k).2.1 x hx

/-- Odd alternating Maclaurin lower bound on `Real.sin x` (`m = 2 k + 1`, valid for `0 ≤ x`). -/
theorem fourierProfileSinTaylor_odd_le_sin (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    fourierProfileSinTaylor (2 * k + 1) x ≤ Real.sin x :=
  (fourierProfileTaylor_cycle k).2.2.2 x hx

theorem fourierProfileCosTaylor_eight_eq (x : ℝ) :
    fourierProfileCosTaylor 8 x = fourierProfileCosPoly16 x := by
  unfold fourierProfileCosTaylor fourierProfileCosPoly16
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num
  ring

/-- Degree-16 Maclaurin upper bound `Real.cos x ≤ P_{16}(x)` for all `x : ℝ`
(`sections/fourier.tex`, line 1881). -/
theorem cos_le_fourierProfileCosPoly16 (x : ℝ) :
    Real.cos x ≤ fourierProfileCosPoly16 x := by
  rw [← fourierProfileCosTaylor_eight_eq]
  exact cos_le_fourierProfileCosTaylor_even 4 x

/-- Exact residual factorization `1 - x^2 / 2 + κ * x^3 - P_{16}(x) = x^3 * Q_{13}(x)`
(`sections/fourier.tex`, line 1882). -/
theorem fourierCosinePolyQ13_residual_eq (x : ℝ) :
    1 - x ^ 2 / 2 + fourierProfileKappa * x ^ 3 - fourierProfileCosPoly16 x =
      x ^ 3 * fourierCosinePolyQ13 x := by
  unfold fourierProfileKappa fourierProfileCosPoly16 fourierCosinePolyQ13
  ring

/-! ## 2. `C12` and `C13`: Positivity of `fourierCosinePolyQ13` on `[0, 625 / 124]` -/

/-- Exact rational linear-root and sum-of-squares certificate proving
`(2479189 / 65585520000 : ℝ) < fourierCosinePolyQ13 x` for every `x ≤ 7045 / 751`
(covering both `C12` on `[0, 5]` and `C13` on `[5, 625 / 124]`, since
`625 / 124 < 5.05 < 9.38 < 7045 / 751`). -/
theorem certFourierCosineQ13_Iic {x : ℝ} (hx : x ≤ 7045 / 751) :
    (2479189 / 65585520000 : ℝ) < fourierCosinePolyQ13 x := by
  set y : ℝ := x - 4
  have hlin : 0 ≤ (7045 / 751 : ℝ) - x := sub_nonneg.mpr hx
  let sqA : ℝ :=
    ((4235893 / 5000 : ℝ) + (1147045101 / 10000 : ℝ) * y + (-46135617 / 2000 : ℝ) * y ^ 2 +
        (-34161381 / 5000 : ℝ) * y ^ 3 + (-607677 / 5000 : ℝ) * y ^ 4 +
        (143753 / 5000 : ℝ) * y ^ 5 + y ^ 6) ^ 2
  let sqB : ℝ :=
    ((-850761 / 10000 : ℝ) + (942849519 / 10000 : ℝ) * y + (87384803 / 2500 : ℝ) * y ^ 2 +
        (-336647 / 200 : ℝ) * y ^ 3 + (-3272657 / 5000 : ℝ) * y ^ 4 +
        (-33911 / 1250 : ℝ) * y ^ 5) ^ 2
  let sos : ℝ :=
    (2436298147 / 51081030000000000000000 : ℝ) * (sqA + sqB) +
      (1581638611024192661006722473961384675721039430827 /
          18243900996677207474170942237117637112750000000000000000000000 : ℝ) *
        (1 + (1 / 4 : ℝ) * y) ^ 2 +
      (8055080146062626370785951533824570814360831 /
          13863122074006358758359047162619750000000000000000000000 : ℝ) *
        (y - (1 / 4 : ℝ) * y ^ 2) ^ 2 +
      (1496948165227358805341646608538946733 /
          28676620111797825213227556375000000000000000000000 : ℝ) *
        (y ^ 2 - (1 / 4 : ℝ) * y ^ 3) ^ 2 +
      (21687805356963906354258410331473 /
          152534942908600296169125000000000000000000000 : ℝ) *
        (y ^ 3 + (1 / 4 : ℝ) * y ^ 4) ^ 2 +
      (107072728822201635405181 /
          54090309381933825000000000000000000000 : ℝ) *
        (y ^ 4 + (1 / 10 : ℝ) * y ^ 5) ^ 2 +
      (301983668941 / 9590463382500000000000000000 : ℝ) *
        (y ^ 5 - (1 / 20 : ℝ) * y ^ 6) ^ 2 +
      (54799792529561244228000041511216162994103407448980964759 /
          54804678594018331252409510480301381886701000000000000000000000000 : ℝ) +
      (29031966217613339333599179749464977849045469019613661 /
          291902415946835319586735075793882193804000000000000000000000000 : ℝ) * y ^ 2 +
      (2922318146770945992816596868461785354972860839 /
          310533934457742436187242656442682400000000000000000000000 : ℝ) * y ^ 4 +
      (1037397033925054820885032651794244171 /
          2553762087878099462402454000000000000000000000000 : ℝ) * y ^ 6 +
      (54502440061885520048539545372371 /
          488111817307520947741200000000000000000000000 : ℝ) * y ^ 8 +
      (661389028082275725558167 /
          772718705456197500000000000000000000000 : ℝ) * y ^ 10 +
      (383316551631059 / 3836185353000000000000000000000 : ℝ) * y ^ 12
  have hsos_nonneg : 0 ≤ sos := by
    dsimp [sos, sqA, sqB]
    positivity
  have hid :
      fourierCosinePolyQ13 x - (2479189 / 65585520000 : ℝ) =
        (186730136220830846686728832517576766663040319 /
            6574793651569471094996263536466113225029982572544000 : ℝ) +
          ((7045 / 751 : ℝ) - x) * sos := by
    unfold fourierCosinePolyQ13
    dsimp [sos, sqA, sqB, y]
    ring
  have hprod : 0 ≤ ((7045 / 751 : ℝ) - x) * sos := mul_nonneg hlin hsos_nonneg
  have hr0 :
      (0 : ℝ) <
        186730136220830846686728832517576766663040319 /
          6574793651569471094996263536466113225029982572544000 := by
    norm_num
  linarith

/-- `CERT-FOURIER-COSINE-Q13-MAIN` (`C12`, anchor `j:fourier:scalar-cosine`):
`(2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x` for all `x ∈ [0, 5]`. -/
theorem certFourierCosineQ13Main {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 5) :
    (2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x :=
  (certFourierCosineQ13_Iic (hx.2.trans (by norm_num))).le

/-- `CERT-FOURIER-COSINE-Q13-TAIL` (`C13`, anchor `j:fourier:scalar-cosine`):
`(2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x` for all `x ∈ [5, 625 / 124]`. -/
theorem certFourierCosineQ13Tail {x : ℝ} (hx : x ∈ Set.Icc (5 : ℝ) (625 / 124)) :
    (2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x :=
  (certFourierCosineQ13_Iic (hx.2.trans (by norm_num))).le

/-- Combined positivity bound `(2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x`
across `[0, 625 / 124]` (`C12` + `C13`). -/
theorem certFourierCosineQ13_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (625 / 124)) :
    (2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x :=
  (certFourierCosineQ13_Iic (hx.2.trans (by norm_num))).le

/-- Packaged certificate statement for `C12` and `C13`. -/
theorem certFourierCosineQ13 :
    (∀ x ∈ Set.Icc (0 : ℝ) 5, (2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x) ∧
      (∀ x ∈ Set.Icc (5 : ℝ) (625 / 124),
        (2479189 / 65585520000 : ℝ) ≤ fourierCosinePolyQ13 x) :=
  ⟨fun _ hx => certFourierCosineQ13Main hx, fun _ hx => certFourierCosineQ13Tail hx⟩

/-! ## 3. `C14`: Slope-jump positivity at `z = 4` and enclosures of `cos 4`, `sin 4`, `A_0`, `B_0(4)` -/

/-- `CERT-FOURIER-PROFILE-JUMP4` (`C14`, polynomial box part on `[3999 / 1000, 4]`):
`0 < fourierProfileJump4Poly x` for all `x ∈ Set.Icc (3999 / 1000 : ℝ) 4`
(in fact `fourierProfileJump4Poly x ≥ 967616288 / 638512875 > 3 / 2` on `[3, 4]`). -/
theorem certFourierProfileJump4Poly_pos {x : ℝ}
    (hx : x ∈ Set.Icc (3999 / 1000 : ℝ) 4) :
    0 < fourierProfileJump4Poly x := by
  set t : ℝ := 4 - x
  have ht0 : 0 ≤ t := sub_nonneg.mpr hx.2
  have ht1 : t ≤ 1 := by linarith [hx.1]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have h1t3 : 0 ≤ 1 - t ^ 3 := by
    have hfac : 1 - t ^ 3 = (1 - t) * (1 + t + t ^ 2) := by ring
    rw [hfac]
    positivity
  have hid :
      fourierProfileJump4Poly x =
        (967616288 / 638512875 : ℝ) +
          (165218619142 / 638512875 : ℝ) * t +
          t ^ 2 * ((517158149 / 48648600 : ℝ) + (112006109 / 2606175 : ℝ) * (1 - t) +
            (11263573 / 2245320 : ℝ) * (1 - t ^ 2)) +
          t ^ 5 * ((13776025709 / 6286896000 : ℝ) + (180463 / 1458000 : ℝ) * t +
            (256747 / 7144200 : ℝ) * (1 - t ^ 2) + (97613 / 12700800 : ℝ) * (1 - t ^ 3)) +
          t ^ 9 * ((10237 / 6048000 : ℝ) + (4643 / 23328000 : ℝ) * (1 - t)) +
          t ^ 11 * ((25417 / 1026432000 : ℝ) + (6469 / 1437004800 : ℝ) * (1 - t)) +
          t ^ 13 * ((103577 / 261534873600 : ℝ) + (373 / 17435658240 : ℝ) * (1 - t)) +
          t ^ 15 * ((31 / 55794106368 : ℝ) + (17 / 2988969984000 : ℝ) * (1 - t)) := by
    unfold fourierProfileJump4Poly
    dsimp [t]
    ring
  rw [hid]
  positivity

/-- Pointwise comparison `fourierProfileJump4Poly x ≤ 258 * Real.sin x + 119 * (1 - Real.cos x)`
for every `x ≥ 0`, obtained by combining `fourierProfileSinTaylor 7 x ≤ Real.sin x`
(`x^{15}` lower Taylor bound) and `Real.cos x ≤ fourierProfileCosPoly16 x`
(`x^{16}` upper Taylor bound). -/
theorem fourierProfileJump4Poly_le_trig {x : ℝ} (hx : 0 ≤ x) :
    fourierProfileJump4Poly x ≤ 258 * Real.sin x + 119 * (1 - Real.cos x) := by
  have hsin := fourierProfileSinTaylor_odd_le_sin 3 hx
  have hcos := cos_le_fourierProfileCosPoly16 x
  have hsin_eq :
      fourierProfileSinTaylor (2 * 3 + 1) x =
        x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
          x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 := by
    unfold fourierProfileSinTaylor
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  rw [hsin_eq] at hsin
  unfold fourierProfileJump4Poly fourierProfileCosPoly16 at *
  linarith

/-- `CERT-FOURIER-PROFILE-JUMP4` (`C14`, trigonometric slope-jump inequality at `z = 4`,
`sections/fourier.tex`, line 1898):
`0 < 258 * Real.sin 4 + 119 * (1 - Real.cos 4)`. -/
theorem certFourierProfileJump4_trig :
    0 < 258 * Real.sin 4 + 119 * (1 - Real.cos 4) := by
  have hp : 0 < fourierProfileJump4Poly 4 :=
    certFourierProfileJump4Poly_pos ⟨by norm_num, le_rfl⟩
  have hle := fourierProfileJump4Poly_le_trig (by norm_num : (0 : ℝ) ≤ 4)
  linarith

/-- Packaged `C14` (`CERT-FOURIER-PROFILE-JUMP4`): polynomial positivity on `[3999 / 1000, 4]`
together with the exact trigonometric slope-jump bound `0 < 258 * sin 4 + 119 * (1 - cos 4)`. -/
theorem certFourierProfileJump4 :
    (∀ x ∈ Set.Icc (3999 / 1000 : ℝ) 4, 0 < fourierProfileJump4Poly x) ∧
      0 < 258 * Real.sin 4 + 119 * (1 - Real.cos 4) :=
  ⟨fun _ hx => certFourierProfileJump4Poly_pos hx, certFourierProfileJump4_trig⟩

/-- Strict negativity `Real.cos 4 < -653 / 1000` (in particular `0 < 1 - Real.cos 4`). -/
theorem cos_four_lt : Real.cos 4 < (-653 / 1000 : ℝ) := by
  have h := cos_le_fourierProfileCosPoly16 4
  have hval : fourierProfileCosPoly16 4 < (-653 / 1000 : ℝ) := by
    unfold fourierProfileCosPoly16
    norm_num
  linarith

/-- Strict positivity `0 < 1 - Real.cos 4`. -/
theorem one_sub_cos_four_pos : 0 < 1 - Real.cos 4 := by
  linarith [cos_four_lt]

/-- Strict enclosure `fourierProfileA0 ∈ (0, 1)` (hence `fourierProfileA0 ∈ (0, 1]`,
`sections/fourier.tex`, line 1887). -/
theorem fourierProfileA0_pos : 0 < fourierProfileA0 := by
  unfold fourierProfileA0 fourierProfileA
  exact div_pos (by norm_num) one_sub_cos_four_pos

theorem fourierProfileA0_lt_one : fourierProfileA0 < 1 := by
  unfold fourierProfileA0 fourierProfileA
  rw [div_lt_one one_sub_cos_four_pos]
  have h := cos_le_fourierProfileCosPoly16 4
  have hval : (16 * (129 / 1250) : ℝ) < 1 - fourierProfileCosPoly16 4 := by
    unfold fourierProfileCosPoly16
    norm_num
  linarith

theorem fourierProfileA0_le_one : fourierProfileA0 ≤ 1 :=
  fourierProfileA0_lt_one.le

theorem fourierProfileA0_mem_Ioc : fourierProfileA0 ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨fourierProfileA0_pos, fourierProfileA0_le_one⟩

/-- Lower bound `4 ≤ B_0(4) = 6 + (4^2 - 6) * Real.cos 4 - 4 * 4 * Real.sin 4`
(in fact `11 < B_0(4)`), anchoring the convexity proof on `[4, 2π]`
(`sections/fourier.tex`, line 1896). -/
theorem fourierProfileB0_four_ge :
    (4 : ℝ) ≤ 6 + ((4 : ℝ) ^ 2 - 6) * Real.cos 4 - 4 * (4 : ℝ) * Real.sin 4 := by
  have hcos := fourierProfileCosTaylor_odd_le_cos 3 4
  have hsin := sin_le_fourierProfileSinTaylor_even 3 (by norm_num : (0 : ℝ) ≤ 4)
  have hnum :
      (11 : ℝ) <
        6 + 10 * fourierProfileCosTaylor (2 * 3 + 1) 4 -
          16 * fourierProfileSinTaylor (2 * 3) 4 := by
    unfold fourierProfileCosTaylor fourierProfileSinTaylor
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  linarith

/-! ## 4. `C15` and `C16`: Positivity of the cotangent-surplus denominator and numerator -/

/-- `CERT-FOURIER-COT-DENOM-POS` (`C15`, anchor `j:fourier:quadrature`):
`0 < 1 - x^2 / 6 + x^4 / 120 - x^6 / 5040` for all `x ∈ Set.Icc (0 : ℝ) (6 / 5)`. -/
theorem certFourierCotDenomPos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (6 / 5)) :
    0 < 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 := by
  have hx2 : x ^ 2 ≤ (36 / 25 : ℝ) := by nlinarith [hx.1, hx.2]
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have htail : 0 ≤ (x ^ 4 / 120) * (1 - x ^ 2 / 42) :=
    mul_nonneg (by positivity) (by linarith)
  have hid :
      1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 =
        (1 - x ^ 2 / 6) + (x ^ 4 / 120) * (1 - x ^ 2 / 42) := by
    ring
  rw [hid]
  linarith

/-- Global positivity `1 / 10 ≤ 1 / 3 - x^2 / 30 + x^4 / 840` for all `x : ℝ`. -/
theorem certFourierCotNumPos_all (x : ℝ) :
    0 < 1 / 3 - x ^ 2 / 30 + x ^ 4 / 840 := by
  have hid :
      1 / 3 - x ^ 2 / 30 + x ^ 4 / 840 = (x ^ 2 - 14) ^ 2 / 840 + 1 / 10 := by
    ring
  rw [hid]
  positivity

/-- `CERT-FOURIER-COT-NUM-POS` (`C16`, anchor `j:fourier:quadrature`):
`0 < 1 / 3 - x^2 / 30 + x^4 / 840` for all `x ∈ Set.Icc (0 : ℝ) (6 / 5)`. -/
theorem certFourierCotNumPos {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) (6 / 5)) :
    0 < 1 / 3 - x ^ 2 / 30 + x ^ 4 / 840 :=
  certFourierCotNumPos_all x

/-- Nonnegativity of `cotSurplusRationalL x` on `[0, 6 / 5]` (`C15` + `C16`). -/
theorem certFourierCotSurplusRationalL_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (6 / 5)) :
    0 ≤ cotSurplusRationalL x := by
  unfold cotSurplusRationalL
  exact div_nonneg (mul_nonneg hx.1 (certFourierCotNumPos hx).le) (certFourierCotDenomPos hx).le

/-- Strict positivity of `cotSurplusRationalL x` on `(0, 6 / 5]` (`C15` + `C16`). -/
theorem certFourierCotSurplusRationalL_pos {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (6 / 5)) :
    0 < cotSurplusRationalL x := by
  have hx_icc : x ∈ Set.Icc (0 : ℝ) (6 / 5) := ⟨hx.1.le, hx.2⟩
  unfold cotSurplusRationalL
  exact div_pos (mul_pos hx.1 (certFourierCotNumPos hx_icc)) (certFourierCotDenomPos hx_icc)

end BerryEsseen
