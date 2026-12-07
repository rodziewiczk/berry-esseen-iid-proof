module

public import BerryEsseen.Certificates.SupportScaleCerts
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Support-scale bounds (`j:local:support:scale`)

This file formalizes the scale factor `s_n = sqrt(n / (n - 1))` and its
first-order excess `e_n = n * (s_n - 1) - 1 / 2` from `sections/acquisition.tex`
(line 24), and proves Lemma `j:local:support:scale`(i) from the kernel-checked
certificates `CERT-SUPPORT-SCALE-ID-LOWER` (`C32`), `CERT-SUPPORT-SCALE-ID-UPPER`
(`C33`), and `CERT-SUPPORT-SCALE-POS` (`C34`):

* For every real `n > 1`, `0 < supportScaleExcess n`.
* For every real `n ≥ 36` (and hence every integer `n ≥ 36`),
  `0 < supportScaleExcess n` and `supportScaleExcess n < (384 / 1000) / n`.
* At `n = 35`, `(384 / 1000) / 35 < supportScaleExcess 35`, proving that `36` is
  the exact minimum integer index at which the `.384 / n` cap holds.

Parts (ii) and (iii) of Lemma `j:local:support:scale` (`j:local:support:envelope`
and `j:local:ext:global-gaussian-ray`), which involve derivatives of the Gaussian
CDF `Φ`, are not formalized in this module.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-- Support scale factor `s_n = sqrt(n / (n - 1))` (`sections/acquisition.tex`, line 24). -/
def supportScale (n : ℝ) : ℝ :=
  Real.sqrt (n / (n - 1))

/-- Support-scale first-order excess `e_n = n * (s_n - 1) - 1 / 2`
(`sections/acquisition.tex`, line 24). -/
def supportScaleExcess (n : ℝ) : ℝ :=
  n * (supportScale n - 1) - 1 / 2

/-- Ratio positivity `0 < n / (n - 1)` for `1 < n`. -/
theorem div_sub_one_pos_of_one_lt {n : ℝ} (hn : 1 < n) :
    0 < n / (n - 1) :=
  div_pos (by linarith) (sub_pos.mpr hn)

/-- Positivity `0 < supportScale n` for `1 < n`. -/
theorem supportScale_pos {n : ℝ} (hn : 1 < n) :
    0 < supportScale n :=
  Real.sqrt_pos.mpr (div_sub_one_pos_of_one_lt hn)

/-- Squaring identity `(supportScale n)^2 = n / (n - 1)` for `1 < n`. -/
theorem supportScale_sq {n : ℝ} (hn : 1 < n) :
    (supportScale n) ^ 2 = n / (n - 1) :=
  Real.sq_sqrt (div_sub_one_pos_of_one_lt hn).le

/-- Strict lower bound `1 + 1 / (2 * n) < supportScale n` for every real `n > 1`,
proved from `CERT-SUPPORT-SCALE-ID-LOWER` (`C32`). -/
theorem one_add_inv_two_mul_lt_supportScale {n : ℝ} (hn : 1 < n) :
    1 + 1 / (2 * n) < supportScale n := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  set x : ℝ := 1 / n
  have hx_pos : 0 < x := one_div_pos.mpr hn0
  have h1x : 1 - x = (n - 1) / n := by
    dsimp [x]
    field_simp [hn0.ne']
  have h1x_pos : 0 < 1 - x := by
    rw [h1x]
    exact div_pos hn1 hn0
  have hid := certSupportScaleLowerId x
  have hpos_rhs : 0 < (3 / 4 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x ^ 3 := by positivity
  have hprod : (1 - x) * (1 + (1 / 2 : ℝ) * x) ^ 2 < 1 := by
    linarith [hid, hpos_rhs]
  have hdiv : (1 + (1 / 2 : ℝ) * x) ^ 2 < 1 / (1 - x) :=
    (lt_div_iff₀' h1x_pos).mpr hprod
  have hinv : 1 / (1 - x) = n / (n - 1) := by
    rw [h1x, one_div_div]
  rw [hinv, ← supportScale_sq hn] at hdiv
  have hs_pos : 0 < supportScale n := supportScale_pos hn
  have hlhs : 1 + (1 / 2 : ℝ) * x = 1 + 1 / (2 * n) := by
    dsimp [x]
    ring
  rw [hlhs] at hdiv
  nlinarith [hs_pos, hdiv]

/-- Strict positivity `0 < supportScaleExcess n` for every real `n > 1`. -/
theorem supportScaleExcess_pos {n : ℝ} (hn : 1 < n) :
    0 < supportScaleExcess n := by
  have hn0 : 0 < n := by linarith
  have hlt := one_add_inv_two_mul_lt_supportScale hn
  have hsub : 1 / (2 * n) < supportScale n - 1 := by linarith [hlt]
  have hmul : n * (1 / (2 * n)) < n * (supportScale n - 1) :=
    mul_lt_mul_of_pos_left hsub hn0
  have hhalf : n * (1 / (2 * n)) = 1 / 2 := by
    field_simp [hn0.ne']
  unfold supportScaleExcess
  linarith [hmul, hhalf]

/-- Certified quadratic upper bound `supportScale n < 1 + 1 / (2 * n) + 48 / (125 * n^2)`
for every real `n ≥ 36`, proved from `CERT-SUPPORT-SCALE-ID-UPPER` (`C33`) and
`CERT-SUPPORT-SCALE-POS` (`C34`). -/
theorem supportScale_lt_quadratic_upper {n : ℝ} (hn : 36 ≤ n) :
    supportScale n < 1 + 1 / (2 * n) + 48 / (125 * n ^ 2) := by
  have hn1_lt : 1 < n := by linarith
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := sub_pos.mpr hn1_lt
  set x : ℝ := 1 / n
  have hx_pos : 0 < x := one_div_pos.mpr hn0
  have hx_le : x ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) hn
  have hx_mem : x ∈ Set.Icc (0 : ℝ) (1 / 36 : ℝ) := ⟨hx_pos.le, hx_le⟩
  have hP : 0 < certSupportScalePosPoly x := certSupportScalePos_pos hx_mem
  have hid := certSupportScaleUpperId x
  have hx2P : 0 < x ^ 2 * certSupportScalePosPoly x :=
    mul_pos (sq_pos_of_pos hx_pos) hP
  have hprod : 1 < (1 - x) * (1 + (1 / 2 : ℝ) * x + (48 / 125 : ℝ) * x ^ 2) ^ 2 := by
    linarith [hid, hx2P]
  have h1x : 1 - x = (n - 1) / n := by
    dsimp [x]
    field_simp [hn0.ne']
  have h1x_pos : 0 < 1 - x := by
    rw [h1x]
    exact div_pos hn1 hn0
  have hdiv : 1 / (1 - x) < (1 + (1 / 2 : ℝ) * x + (48 / 125 : ℝ) * x ^ 2) ^ 2 :=
    (div_lt_iff₀' h1x_pos).mpr hprod
  have hinv : 1 / (1 - x) = n / (n - 1) := by
    rw [h1x, one_div_div]
  rw [hinv, ← supportScale_sq hn1_lt] at hdiv
  set R : ℝ := 1 + (1 / 2 : ℝ) * x + (48 / 125 : ℝ) * x ^ 2
  have hR_pos : 0 < R := by
    dsimp [R]
    positivity
  have hs_pos : 0 < supportScale n := supportScale_pos hn1_lt
  have hltR : supportScale n < R := by
    nlinarith [hR_pos, hs_pos, hdiv]
  have hR_eq : R = 1 + 1 / (2 * n) + 48 / (125 * n ^ 2) := by
    dsimp [R, x]
    ring
  rwa [hR_eq] at hltR

/-- Strict upper bound `supportScaleExcess n < (384 / 1000) / n` for every real `n ≥ 36`. -/
theorem supportScaleExcess_lt_of_ge_36 {n : ℝ} (hn : 36 ≤ n) :
    supportScaleExcess n < (384 / 1000 : ℝ) / n := by
  have hn0 : 0 < n := by linarith
  have hlt := supportScale_lt_quadratic_upper hn
  have hsub : supportScale n - 1 < 1 / (2 * n) + 48 / (125 * n ^ 2) := by
    linarith [hlt]
  have hmul : n * (supportScale n - 1) < n * (1 / (2 * n) + 48 / (125 * n ^ 2)) :=
    mul_lt_mul_of_pos_left hsub hn0
  have hrhs : n * (1 / (2 * n) + 48 / (125 * n ^ 2)) - 1 / 2 = (384 / 1000 : ℝ) / n := by
    field_simp [hn0.ne']
    ring
  unfold supportScaleExcess
  linarith [hmul, hrhs]

/-- Continuous-index version of Lemma `j:local:support:scale`(i):
for every real `n ≥ 36`, `0 < e_n < .384 / n`. -/
theorem supportScaleExcess_bounds_of_ge_36 {n : ℝ} (hn : 36 ≤ n) :
    0 < supportScaleExcess n ∧ supportScaleExcess n < (384 / 1000 : ℝ) / n :=
  ⟨supportScaleExcess_pos (by linarith), supportScaleExcess_lt_of_ge_36 hn⟩

/-- Exact statement of manuscript Lemma `j:local:support:scale`(i) for natural
sample sizes: for every `n : ℕ` with `36 ≤ n`,
`0 < supportScaleExcess n` and `supportScaleExcess n < (384 / 1000) / n`. -/
theorem supportScaleExcess_bounds_nat {n : ℕ} (hn : 36 ≤ n) :
    0 < supportScaleExcess (n : ℝ) ∧
      supportScaleExcess (n : ℝ) < (384 / 1000 : ℝ) / (n : ℝ) :=
  supportScaleExcess_bounds_of_ge_36 (by exact_mod_cast hn)

/-- Sharpness at `n = 35`: `(384 / 1000) / 35 < supportScaleExcess 35`, confirming
that `n = 36` is the smallest integer index for which `e_n < .384 / n` holds. -/
theorem supportScaleExcess_gt_at_35 :
    (384 / 1000 : ℝ) / (35 : ℝ) < supportScaleExcess (35 : ℝ) := by
  have hid := certSupportScaleUpperId (1 / 35 : ℝ)
  have hneg := certSupportScalePos_neg_at_inv35
  have hprod_neg : (1 / 35 : ℝ) ^ 2 * certSupportScalePosPoly (1 / 35 : ℝ) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hneg
  have hlt1 : (1 - (1 / 35 : ℝ)) *
      (1 + (1 / 2 : ℝ) * (1 / 35 : ℝ) + (48 / 125 : ℝ) * (1 / 35 : ℝ) ^ 2) ^ 2 < 1 := by
    linarith [hid, hprod_neg]
  have h1x : (0 : ℝ) < 1 - (1 / 35 : ℝ) := by norm_num
  have hdiv : (1 + (1 / 2 : ℝ) * (1 / 35 : ℝ) + (48 / 125 : ℝ) * (1 / 35 : ℝ) ^ 2) ^ 2 <
      1 / (1 - (1 / 35 : ℝ)) :=
    (lt_div_iff₀' h1x).mpr hlt1
  have hratio : (1 : ℝ) / (1 - (1 / 35 : ℝ)) = (35 : ℝ) / ((35 : ℝ) - 1) := by norm_num
  rw [hratio, ← supportScale_sq (by norm_num : (1 : ℝ) < 35)] at hdiv
  have hs_pos : 0 < supportScale (35 : ℝ) := supportScale_pos (by norm_num)
  have hbase : 1 + (1 / 2 : ℝ) * (1 / 35 : ℝ) + (48 / 125 : ℝ) * (1 / 35 : ℝ) ^ 2 <
      supportScale (35 : ℝ) := by
    nlinarith [hs_pos, hdiv]
  unfold supportScaleExcess
  linarith [hbase]

/-- The upper bound `e_n < .384 / n` cannot be extended from `n ≥ 36` to `n ≥ 35`. -/
theorem not_forall_supportScaleExcess_lt_of_ge_35 :
    ¬ ∀ n : ℕ, 35 ≤ n → supportScaleExcess (n : ℝ) < (384 / 1000 : ℝ) / (n : ℝ) := by
  intro h
  exact lt_asymm (h 35 (le_refl 35)) supportScaleExcess_gt_at_35

end BerryEsseen
