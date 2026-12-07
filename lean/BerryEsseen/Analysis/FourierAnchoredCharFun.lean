module

public import BerryEsseen.Analysis.FourierClosedRouteDefinitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Anchored Characteristic-Function Bounds and Certificate `C11` (`j:fourier:anchor`)

This module formalizes Lemma `j:fourier:anchor` (`sections/fourier.tex`, lines 1775–1801)
and polynomial identity certificate `C11` (`CERT-FOURIER-ANCHOR-IMAG`) for the Wave-2
closed-CDF Fourier route:

1. **Certificate `C11` (`certFourierAnchorImag`):**
   `(18 r^3 + 29 r^2 + 1)(2 r + 1) - 36 r^2 (r + 1)^2 = (r - 1)^2 (4 r + 1)`, yielding
   `r^2 (r + 1)^2 / (2 r + 1) ≤ (18 r^3 + 29 r^2 + 1) / 36` for all `r ≥ 0`.
2. **Sinc integral representation, monotonicity, and Lipschitz bounds (`lines 1783–1785`):**
   `Real.sinc t = ∫ s in 0..1, Real.cos (s * t)`, antitonicity of `Real.sinc` on `[0, π]`,
   and `|Real.sinc a - Real.sinc b| ≤ min (|a - b| / 2) (|a ^ 2 - b ^ 2| / 6)`.
3. **Lemma `j:fourier:anchor` (`lines 1775–1801`):**
   For every `StandardizedLaw P` and `u ∈ [0, π]`:
   - `Real.cos u ≤ (marginalCharFun P u).re` (`StandardizedLaw.re_marginalCharFun_ge_cos`),
   - `(marginalCharFun P u).re ≤ Real.cos u + (thirdAbsoluteMoment P - 1) * u ^ 3 / 6`
     (`StandardizedLaw.re_marginalCharFun_le_cos_add`),
   - `(marginalCharFun P u).im ^ 2 ≤ (u ^ 6 / 36) * (thirdAbsoluteMoment P - 1) *
       (thirdAbsoluteMoment P + 5 / 3)` (`StandardizedLaw.im_marginalCharFun_sq_le_anchor`,
     valid for all `u : ℝ`),
   - packaged in `StandardizedLaw.anchored_marginalCharFun`, together with the skewness square
     corollary `thirdSignedMoment P ^ 2 ≤ (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3)`
     and the `compensatedRealGapA` comparison bound on `[0, π]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Certificate `C11` (`CERT-FOURIER-ANCHOR-IMAG`) -/

/-- **Certificate `C11` (`CERT-FOURIER-ANCHOR-IMAG`, `sections/fourier.tex`, line 1797):**
exact polynomial factorization
`(18 r^3 + 29 r^2 + 1)(2 r + 1) - 36 r^2 (r + 1)^2 = (r - 1)^2 (4 r + 1)`. -/
theorem certFourierAnchorImag (r : ℝ) :
    (18 * r ^ 3 + 29 * r ^ 2 + 1) * (2 * r + 1) - 36 * r ^ 2 * (r + 1) ^ 2 =
      (r - 1) ^ 2 * (4 * r + 1) := by
  ring

/-- Nonnegativity of `certFourierAnchorImag` on `[0, ∞)`. -/
theorem certFourierAnchorImag_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (18 * r ^ 3 + 29 * r ^ 2 + 1) * (2 * r + 1) - 36 * r ^ 2 * (r + 1) ^ 2 := by
  rw [certFourierAnchorImag]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- Rational majorant `r^2 (r + 1)^2 / (2 r + 1) ≤ (18 r^3 + 29 r^2 + 1) / 36` for `r ≥ 0`
(`sections/fourier.tex`, lines 1796–1798). -/
theorem anchorImag_rat_le_cubic {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * (r + 1) ^ 2 / (2 * r + 1) ≤ (18 * r ^ 3 + 29 * r ^ 2 + 1) / 36 := by
  have hden : 0 < 2 * r + 1 := by linarith
  rw [div_le_div_iff₀ hden (by norm_num)]
  linarith [certFourierAnchorImag_nonneg hr]

/-! ## 2. Sinc integral representation, monotonicity, and Lipschitz bounds -/

private theorem hasDerivAt_congr_eq {f g : ℝ → ℝ} {f' g' s : ℝ}
    (h : HasDerivAt f f' s) (hf : f = g) (hf' : f' = g') : HasDerivAt g g' s := by
  subst hf; subst hf'; exact h

private theorem cos_sub_cos_eq (x y : ℝ) :
    Real.cos x - Real.cos y =
      -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) := by
  have hcos1 := Real.cos_add ((x + y) / 2) ((x - y) / 2)
  have hcos2 := Real.cos_sub ((x + y) / 2) ((x - y) / 2)
  have hx : (x + y) / 2 + (x - y) / 2 = x := by ring
  have hy : (x + y) / 2 - (x - y) / 2 = y := by ring
  rw [hx] at hcos1
  rw [hy] at hcos2
  linarith

private theorem abs_cos_sub_cos_le_one (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [cos_sub_cos_eq, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 := by
    calc
      |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
      _ = |x - y| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have hmul : 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| ≤
      (2 * 1) * (|x - y| / 2) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _) (by norm_num)
  linarith

private theorem abs_cos_sub_cos_le_sq_sub (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ |x ^ 2 - y ^ 2| / 2 := by
  rw [cos_sub_cos_eq, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have h1 : |Real.sin ((x + y) / 2)| ≤ |x + y| / 2 := by
    calc
      |Real.sin ((x + y) / 2)| ≤ |(x + y) / 2| := Real.abs_sin_le_abs
      _ = |x + y| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have h2 : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 := by
    calc
      |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
      _ = |x - y| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have hmul : 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| ≤
      (2 * (|x + y| / 2)) * (|x - y| / 2) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _) (by positivity)
  have hsq : (2 * (|x + y| / 2)) * (|x - y| / 2) = |x ^ 2 - y ^ 2| / 2 := by
    have hprod : |x + y| * |x - y| = |x ^ 2 - y ^ 2| := by
      rw [← abs_mul]
      congr 1
      ring
    linarith
  linarith

/-- Singularity-free identity `x * Real.sinc x = Real.sin x` for all `x : ℝ`. -/
theorem mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rw [Real.sinc_apply]
  split_ifs with hx
  · simp [hx]
  · exact mul_div_cancel₀ _ hx

/-- Integral representation `Real.sinc t = ∫ s in 0..1, Real.cos (s * t)`
(`sections/fourier.tex`, line 1783). -/
theorem sinc_eq_integral_cos (t : ℝ) :
    Real.sinc t = ∫ s in (0 : ℝ)..1, Real.cos (s * t) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [Real.sinc_of_ne_zero ht]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Real.sin (u * t) / t) (Real.cos (s * t)) s := by
      intro s _
      have hmul : HasDerivAt (fun u : ℝ => u * t) t s := by
        simpa using (hasDerivAt_id' s).mul_const t
      have hsin := (Real.hasDerivAt_sin (s * t)).comp s hmul
      refine hasDerivAt_congr_eq (hsin.div_const t) (by ext u; simp) ?_
      field_simp [ht]
    have hint : IntervalIntegrable (fun s : ℝ => Real.cos (s * t)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp

/-- First sinc Lipschitz bound `|Real.sinc a - Real.sinc b| ≤ |a - b| / 2`
(`sections/fourier.tex`, line 1785). -/
theorem abs_sinc_sub_sinc_le_half (a b : ℝ) :
    |Real.sinc a - Real.sinc b| ≤ |a - b| / 2 := by
  rw [sinc_eq_integral_cos a, sinc_eq_integral_cos b,
    ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun s : ℝ => Real.cos (s * a) - Real.cos (s * b))
    (g := fun s : ℝ => s * |a - b|)
    (μ := volume) zero_le_one
    (Filter.Eventually.of_forall fun s hs => by
      rw [Real.norm_eq_abs]
      calc
        |Real.cos (s * a) - Real.cos (s * b)| ≤ |s * a - s * b| :=
          abs_cos_sub_cos_le_one _ _
        _ = s * |a - b| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hs.1.le])
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_eval : (∫ s in (0 : ℝ)..1, s * |a - b|) = |a - b| / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => u ^ 2 / 2 * |a - b|) (s * |a - b|) s := by
      intro s _
      refine hasDerivAt_congr_eq
        ((((hasDerivAt_id' s).pow 2).div_const (2 : ℝ)).mul_const |a - b|) ?_ ?_
      · ext u; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [div_eq_mul_inv, mul_comm]
  linarith

/-- Second sinc Lipschitz bound `|Real.sinc a - Real.sinc b| ≤ |a ^ 2 - b ^ 2| / 6`
(`sections/fourier.tex`, line 1785). -/
theorem abs_sinc_sub_sinc_le_sq_sub_div_six (a b : ℝ) :
    |Real.sinc a - Real.sinc b| ≤ |a ^ 2 - b ^ 2| / 6 := by
  rw [sinc_eq_integral_cos a, sinc_eq_integral_cos b,
    ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun s : ℝ => Real.cos (s * a) - Real.cos (s * b))
    (g := fun s : ℝ => s ^ 2 * (|a ^ 2 - b ^ 2| / 2))
    (μ := volume) zero_le_one
    (Filter.Eventually.of_forall fun s _ => by
      rw [Real.norm_eq_abs]
      calc
        |Real.cos (s * a) - Real.cos (s * b)| ≤ |(s * a) ^ 2 - (s * b) ^ 2| / 2 :=
          abs_cos_sub_cos_le_sq_sub _ _
        _ = s ^ 2 * (|a ^ 2 - b ^ 2| / 2) := by
          have hsq : (s * a) ^ 2 - (s * b) ^ 2 = s ^ 2 * (a ^ 2 - b ^ 2) := by ring
          rw [hsq, abs_mul, abs_of_nonneg (sq_nonneg s)]
          ring)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_eval : (∫ s in (0 : ℝ)..1, s ^ 2 * (|a ^ 2 - b ^ 2| / 2)) = |a ^ 2 - b ^ 2| / 6 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => u ^ 3 / 3 * (|a ^ 2 - b ^ 2| / 2))
          (s ^ 2 * (|a ^ 2 - b ^ 2| / 2)) s := by
      intro s _
      refine hasDerivAt_congr_eq
        ((((hasDerivAt_id' s).pow 3).div_const (3 : ℝ)).mul_const (|a ^ 2 - b ^ 2| / 2)) ?_ ?_
      · ext u; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
    ring
  linarith

/-- Combined sinc Lipschitz inequality
`|Real.sinc a - Real.sinc b| ≤ min (|a - b| / 2) (|a ^ 2 - b ^ 2| / 6)`
(`sections/fourier.tex`, line 1785). -/
theorem abs_sinc_sub_sinc_le_min (a b : ℝ) :
    |Real.sinc a - Real.sinc b| ≤ min (|a - b| / 2) (|a ^ 2 - b ^ 2| / 6) :=
  le_min (abs_sinc_sub_sinc_le_half a b) (abs_sinc_sub_sinc_le_sq_sub_div_six a b)

/-- `Real.sinc` is antitone on `[0, π]`. -/
theorem antitoneOn_sinc_Icc_zero_pi : AntitoneOn Real.sinc (Set.Icc (0 : ℝ) Real.pi) := by
  intro x hx y hy hxy
  suffices h : 0 ≤ Real.sinc x - Real.sinc y by linarith
  rw [sinc_eq_integral_cos x, sinc_eq_integral_cos y,
    ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
  have hdiff : Real.cos (s * x) - Real.cos (s * y) =
      2 * Real.sin ((s * y + s * x) / 2) * Real.sin ((s * y - s * x) / 2) := by
    rw [cos_sub_cos_eq]
    have hneg : (s * x - s * y) / 2 = -((s * y - s * x) / 2) := by ring
    have hadd : (s * x + s * y) / 2 = (s * y + s * x) / 2 := by ring
    rw [hadd, hneg, Real.sin_neg]
    ring
  rw [hdiff]
  have hs1_nn : 0 ≤ (s * y + s * x) / 2 := by nlinarith [hs.1, hx.1, hy.1]
  have hs1_pi : (s * y + s * x) / 2 ≤ Real.pi := by
    have hsx : s * x ≤ Real.pi := by nlinarith [hs.1, hs.2, hx.1, hx.2]
    have hsy : s * y ≤ Real.pi := by nlinarith [hs.1, hs.2, hy.1, hy.2]
    linarith
  have hs2_nn : 0 ≤ (s * y - s * x) / 2 := by
    have hsub : s * x ≤ s * y := mul_le_mul_of_nonneg_left hxy hs.1
    linarith
  have hs2_pi : (s * y - s * x) / 2 ≤ Real.pi := by
    have hsx : 0 ≤ s * x := mul_nonneg hs.1 hx.1
    have hsy : s * y ≤ Real.pi := by nlinarith [hs.1, hs.2, hy.1, hy.2]
    linarith
  exact mul_nonneg
    (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hs1_nn hs1_pi))
    (Real.sin_nonneg_of_nonneg_of_le_pi hs2_nn hs2_pi)

/-! ## 3. Real and imaginary integral representations of `marginalCharFun` -/

/-- `(marginalCharFun P u).re = ∫ x, Real.cos (u * x) ∂P`. -/
theorem re_marginalCharFun_eq_integral_cos (P : ProbabilityMeasure ℝ) (u : ℝ) :
    (marginalCharFun P u).re = ∫ x : ℝ, Real.cos (u * x) ∂(P : Measure ℝ) := by
  rw [marginalCharFun_apply]
  have hint : Integrable (fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
      (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    have hmul : (u : ℂ) * (x : ℂ) * Complex.I = (((u * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hre := Complex.reCLM.integral_comp_comm hint
  dsimp at hre
  rw [← hre]
  congr 1
  ext x
  have hmul : (u : ℂ) * (x : ℂ) * Complex.I = (((u * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hmul, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `(marginalCharFun P u).im = ∫ x, Real.sin (u * x) ∂P`. -/
theorem im_marginalCharFun_eq_integral_sin (P : ProbabilityMeasure ℝ) (u : ℝ) :
    (marginalCharFun P u).im = ∫ x : ℝ, Real.sin (u * x) ∂(P : Measure ℝ) := by
  rw [marginalCharFun_apply]
  have hint : Integrable (fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
      (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    have hmul : (u : ℂ) * (x : ℂ) * Complex.I = (((u * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have him := Complex.imCLM.integral_comp_comm hint
  dsimp at him
  rw [← him]
  congr 1
  ext x
  have hmul : (u : ℂ) * (x : ℂ) * Complex.I = (((u * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hmul, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-! ## 4. Pointwise kernel inequalities and Lemma `j:fourier:anchor` -/

/-- Pointwise anchored cosine comparison (`sections/fourier.tex`, line 1788): for `u ≥ 0` and `r ≥ 0`,
`|cos(u r) - cos u + (u sin u / 2)(r^2 - 1)| ≤ (u^3 / 12) (r - 1)^2 (2 r + 1)`. -/
theorem abs_cos_mul_sub_quad_le {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |Real.cos (u * r) - Real.cos u + (u * Real.sin u / 2) * (r ^ 2 - 1)| ≤
      (u ^ 3 / 12) * (r - 1) ^ 2 * (2 * r + 1) := by
  let g : ℝ → ℝ := fun t => Real.cos (u * t) - Real.cos u + (u * Real.sin u / 2) * (t ^ 2 - 1)
  let g' : ℝ → ℝ := fun t => u ^ 2 * t * (Real.sinc u - Real.sinc (u * t))
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => u * s) u t := by
      simpa using (hasDerivAt_id' t).const_mul u
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (u * s)) (-Real.sin (u * t) * u) t :=
      (Real.hasDerivAt_cos (u * t)).comp t hmul
    have hquad : HasDerivAt (fun s : ℝ => (u * Real.sin u / 2) * (s ^ 2 - 1))
        ((u * Real.sin u / 2) * (2 * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * t) t := by
        refine hasDerivAt_congr_eq (((hasDerivAt_id' t).pow 2).sub (hasDerivAt_const t 1)) ?_ ?_
        · ext s; simp
        · simp
      exact hsq.const_mul (u * Real.sin u / 2)
    have hraw := (hcos.sub (hasDerivAt_const t (Real.cos u))).add hquad
    refine hasDerivAt_congr_eq hraw ?_ ?_
    · ext s; simp [g]
    · dsimp [g']
      have hs1 : Real.sin (u * t) = (u * t) * Real.sinc (u * t) := (mul_sinc_eq_sin (u * t)).symm
      have hs2 : Real.sin u = u * Real.sinc u := (mul_sinc_eq_sin u).symm
      rw [hs1, hs2]
      ring
  have hbound : ∀ t : ℝ, 0 ≤ t → |g' t| ≤ (u ^ 3 / 2) * (t * |t - 1|) := by
    intro t ht
    dsimp [g']
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg ht]
    have hs := abs_sinc_sub_sinc_le_half u (u * t)
    have hdiff : |u - u * t| = u * |t - 1| := by
      have heq : u - u * t = -(u * (t - 1)) := by ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg hu]
    rw [hdiff] at hs
    calc
      u ^ 2 * t * |Real.sinc u - Real.sinc (u * t)| ≤
          u ^ 2 * t * ((u * |t - 1|) / 2) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg u) ht)
      _ = (u ^ 3 / 2) * (t * |t - 1|) := by ring
  rcases le_or_gt 1 r with hr1 | hr1
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (Continuous.intervalIntegrable (by dsimp [g']; fun_prop) 1 r)
    rw [hg1, sub_zero] at hftc
    change |g r| ≤ _
    rw [← hftc, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := g') (g := fun t => (u ^ 3 / 2) * (t ^ 2 - t))
      (μ := volume) hr1
      (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs]
        have ht0 : 0 ≤ t := by linarith [ht.1]
        have ht1 : 0 ≤ t - 1 := by linarith [ht.1]
        calc
          |g' t| ≤ (u ^ 3 / 2) * (t * |t - 1|) := hbound t ht0
          _ = (u ^ 3 / 2) * (t ^ 2 - t) := by rw [abs_of_nonneg ht1]; ring)
      (Continuous.intervalIntegrable (by fun_prop) 1 r)
    have hint_eval : (∫ t in (1 : ℝ)..r, (u ^ 3 / 2) * (t ^ 2 - t)) =
        (u ^ 3 / 12) * (r - 1) ^ 2 * (2 * r + 1) := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) r,
          HasDerivAt (fun s : ℝ => (u ^ 3 / 2) * (s ^ 3 / 3 - s ^ 2 / 2))
            ((u ^ 3 / 2) * (t ^ 2 - t)) t := by
        intro t _
        have hp3 := ((hasDerivAt_id' t).pow 3).div_const (3 : ℝ)
        have hp2 := ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ)
        refine hasDerivAt_congr_eq ((hp3.sub hp2).const_mul (u ^ 3 / 2)) ?_ ?_
        · ext s; simp
        · simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 1 r)]
      ring
    linarith
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (Continuous.intervalIntegrable (by dsimp [g']; fun_prop) r 1)
    rw [hg1, zero_sub] at hftc
    have hgr : g r = -∫ t in r..1, g' t := by linarith
    change |g r| ≤ _
    rw [hgr, abs_neg, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := g') (g := fun t => (u ^ 3 / 2) * (t - t ^ 2))
      (μ := volume) hr1.le
      (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs]
        have ht0 : 0 ≤ t := by linarith [hr, ht.1]
        have ht1 : t - 1 ≤ 0 := by linarith [ht.2]
        calc
          |g' t| ≤ (u ^ 3 / 2) * (t * |t - 1|) := hbound t ht0
          _ = (u ^ 3 / 2) * (t - t ^ 2) := by rw [abs_of_nonpos ht1]; ring)
      (Continuous.intervalIntegrable (by fun_prop) r 1)
    have hint_eval : (∫ t in r..1, (u ^ 3 / 2) * (t - t ^ 2)) =
        (u ^ 3 / 12) * (r - 1) ^ 2 * (2 * r + 1) := by
      have hd : ∀ t ∈ Set.uIcc r 1,
          HasDerivAt (fun s : ℝ => (u ^ 3 / 2) * (s ^ 2 / 2 - s ^ 3 / 3))
            ((u ^ 3 / 2) * (t - t ^ 2)) t := by
        intro t _
        have hp2 := ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ)
        have hp3 := ((hasDerivAt_id' t).pow 3).div_const (3 : ℝ)
        refine hasDerivAt_congr_eq ((hp2.sub hp3).const_mul (u ^ 3 / 2)) ?_ ?_
        · ext s; simp
        · simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) r 1)]
      ring
    linarith

/-- Pointwise quadratic cosine minorant (`sections/fourier.tex`, lines 1791–1793):
for `u ∈ [0, π]` and all `v ∈ ℝ`,
`cos u + (sinc u / 2) u^2 ≤ cos v + (sinc u / 2) v^2`. -/
theorem cos_add_sinc_mul_sq_ge {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) (v : ℝ) :
    Real.cos u + (Real.sinc u / 2) * u ^ 2 ≤ Real.cos v + (Real.sinc u / 2) * v ^ 2 := by
  let J : ℝ → ℝ := fun t => Real.cos t + (Real.sinc u / 2) * t ^ 2
  let J' : ℝ → ℝ := fun t => t * (Real.sinc u - Real.sinc t)
  have hderiv : ∀ t : ℝ, HasDerivAt J (J' t) t := by
    intro t
    have hsq := (((hasDerivAt_id' t).pow 2).const_mul (Real.sinc u / 2))
    refine hasDerivAt_congr_eq ((Real.hasDerivAt_cos t).add hsq) ?_ ?_
    · ext s; simp [J]
    · dsimp [J']
      rw [← mul_sinc_eq_sin t]
      ring
  have hnonneg : ∀ w : ℝ, 0 ≤ w → J u ≤ J w := by
    intro w hw
    rcases le_or_gt w u with hwu | huw
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (Continuous.intervalIntegrable (by dsimp [J']; fun_prop) w u)
      have hnp : ∫ t in w..u, J' t ≤ 0 := by
        have h : 0 ≤ ∫ t in w..u, (-J' t) := by
          refine intervalIntegral.integral_nonneg hwu fun t ht => ?_
          dsimp [J']
          have ht0 : 0 ≤ t := hw.trans ht.1
          have ht_mem : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht0, ht.2.trans hu.2⟩
          have hsinc : Real.sinc u ≤ Real.sinc t := antitoneOn_sinc_Icc_zero_pi ht_mem hu ht.2
          nlinarith
        rw [intervalIntegral.integral_neg] at h
        linarith
      linarith
    · have hpi_ge : J u ≤ J Real.pi := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hderiv t)
          (Continuous.intervalIntegrable (by dsimp [J']; fun_prop) u Real.pi)
        have hnn : 0 ≤ ∫ t in u..Real.pi, J' t := by
          refine intervalIntegral.integral_nonneg hu.2 fun t ht => ?_
          dsimp [J']
          have ht0 : 0 ≤ t := hu.1.trans ht.1
          have ht_mem : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht0, ht.2⟩
          have hsinc : Real.sinc t ≤ Real.sinc u := antitoneOn_sinc_Icc_zero_pi hu ht_mem ht.1
          exact mul_nonneg ht0 (sub_nonneg.mpr hsinc)
        linarith
      rcases le_or_gt w Real.pi with hwpi | hwpi
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hderiv t) (Continuous.intervalIntegrable (by dsimp [J']; fun_prop) u w)
        have hnn : 0 ≤ ∫ t in u..w, J' t := by
          refine intervalIntegral.integral_nonneg huw.le fun t ht => ?_
          dsimp [J']
          have ht0 : 0 ≤ t := hu.1.trans ht.1
          have ht_mem : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht0, ht.2.trans hwpi⟩
          have hsinc : Real.sinc t ≤ Real.sinc u := antitoneOn_sinc_Icc_zero_pi hu ht_mem ht.1
          exact mul_nonneg ht0 (sub_nonneg.mpr hsinc)
        linarith
      · refine hpi_ge.trans ?_
        dsimp [J]
        rw [Real.cos_pi]
        have hsinc_pi : Real.sinc Real.pi = 0 := by
          rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
        have hsinc_nn : 0 ≤ Real.sinc u := by
          rw [← hsinc_pi]
          exact antitoneOn_sinc_Icc_zero_pi hu ⟨Real.pi_pos.le, le_rfl⟩ hu.2
        have hcos_ge : -1 ≤ Real.cos w := Real.neg_one_le_cos w
        have hsq_ge : Real.pi ^ 2 ≤ w ^ 2 :=
          pow_le_pow_left₀ Real.pi_pos.le hwpi.le 2
        have hmul := mul_le_mul_of_nonneg_left hsq_ge (div_nonneg hsinc_nn (by norm_num : (0 : ℝ) ≤ 2))
        linarith
  have heven : J (|v|) = J v := by
    dsimp [J]
    rw [Real.cos_abs, sq_abs]
  change J u ≤ J v
  rw [← heven]
  exact hnonneg (|v|) (abs_nonneg v)

/-- Pointwise anchored sine bound (`sections/fourier.tex`, line 1794): for all `u, x ∈ ℝ`,
`|sin(u x) - x sin u| ≤ (|u|^3 / 6) |x| |x^2 - 1|`. -/
theorem abs_sin_mul_sub_mul_sin_le (u x : ℝ) :
    |Real.sin (u * x) - x * Real.sin u| ≤ (|u| ^ 3 / 6) * |x| * |x ^ 2 - 1| := by
  have hid : Real.sin (u * x) - x * Real.sin u =
      (u * x) * (Real.sinc (u * x) - Real.sinc u) := by
    rw [← mul_sinc_eq_sin (u * x), ← mul_sinc_eq_sin u]
    ring
  rw [hid, abs_mul, abs_mul]
  have hs := abs_sinc_sub_sinc_le_sq_sub_div_six (u * x) u
  have hsq : |(u * x) ^ 2 - u ^ 2| = u ^ 2 * |x ^ 2 - 1| := by
    have heq : (u * x) ^ 2 - u ^ 2 = u ^ 2 * (x ^ 2 - 1) := by ring
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg u)]
  rw [hsq] at hs
  have hpow : |u| ^ 3 = |u| * u ^ 2 := by
    calc
      |u| ^ 3 = |u| * |u| ^ 2 := by ring
      _ = |u| * u ^ 2 := by rw [sq_abs]
  calc
    |u| * |x| * |Real.sinc (u * x) - Real.sinc u| ≤
        |u| * |x| * (u ^ 2 * |x ^ 2 - 1| / 6) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg u) (abs_nonneg x))
    _ = (|u| ^ 3 / 6) * |x| * |x ^ 2 - 1| := by rw [hpow]; ring

private theorem integral_lin3_anchor {μ : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (c₁ c₂ c₃ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
  have h12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add h12 (h₃.const_mul c₃),
    integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem sq_integral_mul_le {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  set a := ∫ x, f x ^ 2 ∂μ
  set b := ∫ x, g x ^ 2 ∂μ
  set c := ∫ x, f x * g x ∂μ
  have ha_nn : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * c + b := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => t ^ 2 * f x ^ 2 + (-2 * t) * (f x * g x) + 1 * g x ^ 2 := by
      ext x; ring
    rw [hexp, integral_lin3_anchor hf2 hfg hg2] at hnn
    linarith
  by_cases ha0 : a = 0
  · have hc0 : c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := hquad ((b + 1) / (2 * c))
        rw [ha0] at h
        have hmul : 2 * ((b + 1) / (2 * c)) * c = b + 1 := by field_simp [hlt.ne]
        linarith
      · have h := hquad ((b + 1) / (2 * c))
        rw [ha0] at h
        have hmul : 2 * ((b + 1) / (2 * c)) * c = b + 1 := by field_simp [hgt.ne']
        linarith
    rw [ha0, hc0]
    norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have h := mul_nonneg ha_pos.le (hquad (c / a))
    have hident : a * ((c / a) ^ 2 * a - 2 * (c / a) * c + b) = a * b - c ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    linarith

/-- Helper bound `(∫ |x| |x^2 - 1| dP)^2 ≤ (ρ - 1)(ρ + 5/3)` from Cauchy–Schwarz and `C11`
(`sections/fourier.tex`, lines 1794–1800). -/
theorem StandardizedLaw.sq_integral_abs_mul_abs_sq_sub_one_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ)) ^ 2 ≤
      (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) := by
  let f : ℝ → ℝ := fun x => |(|x| - 1)| * Real.sqrt (2 * |x| + 1)
  let g : ℝ → ℝ := fun x => |x| * (|x| + 1) / Real.sqrt (2 * |x| + 1)
  have hf_sq_eq : (fun x : ℝ => f x ^ 2) = fun x : ℝ => 2 * |x| ^ 3 - 3 * x ^ 2 + 1 := by
    ext x
    dsimp [f]
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    calc
      (|x| - 1) ^ 2 * (2 * |x| + 1) = 2 * |x| ^ 3 - 3 * |x| ^ 2 + 1 := by ring
      _ = 2 * |x| ^ 3 - 3 * x ^ 2 + 1 := by rw [hsq]
  have hf2 : Integrable (fun x : ℝ => f x ^ 2) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => f x ^ 2) =
        fun x : ℝ => 2 * |x| ^ 3 + (-3) * x ^ 2 + (1 : ℝ) := by
      ext x; rw [congrFun hf_sq_eq x]; ring
    rw [heq]
    exact ((hP.integrable_abs_cube.const_mul 2).add (hP.integrable_sq.const_mul (-3))).add
      (integrable_const 1)
  have hg_sq_eq : (fun x : ℝ => g x ^ 2) =
      fun x : ℝ => |x| ^ 2 * (|x| + 1) ^ 2 / (2 * |x| + 1) := by
    ext x
    dsimp [g]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hg_dom_int : Integrable
      (fun x : ℝ => (18 * |x| ^ 3 + 29 * x ^ 2 + 1) / 36) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => (18 * |x| ^ 3 + 29 * x ^ 2 + 1) / 36) =
        fun x : ℝ => (1 / 2) * |x| ^ 3 + (29 / 36) * x ^ 2 + (1 / 36) := by
      ext x; ring
    rw [heq]
    exact ((hP.integrable_abs_cube.const_mul (1 / 2)).add
      (hP.integrable_sq.const_mul (29 / 36))).add (integrable_const (1 / 36))
  have hg_cont : Continuous (fun x : ℝ => g x ^ 2) := by
    dsimp [g]
    refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_) 2
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg2 : Integrable (fun x : ℝ => g x ^ 2) (P : Measure ℝ) := by
    refine hg_dom_int.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), congrFun hg_sq_eq x, sq_abs]
    have h := anchorImag_rat_le_cubic (abs_nonneg x)
    rw [sq_abs] at h
    exact h
  have hfg_eq : (fun x : ℝ => f x * g x) = fun x : ℝ => |x| * |x ^ 2 - 1| := by
    ext x
    dsimp [f, g]
    have hrt : Real.sqrt (2 * |x| + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfac : |(|x| - 1)| * (|x| + 1) = |x ^ 2 - 1| := by
      calc
        |(|x| - 1)| * (|x| + 1) = |(|x| - 1)| * |(|x| + 1)| := by
          rw [abs_of_pos (by positivity : 0 < |x| + 1)]
        _ = |(|x| - 1) * (|x| + 1)| := (abs_mul _ _).symm
        _ = |(|x| ^ 2 - 1)| := by congr 1; ring
        _ = |x ^ 2 - 1| := by rw [sq_abs]
    calc
      |(|x| - 1)| * Real.sqrt (2 * |x| + 1) * (|x| * (|x| + 1) / Real.sqrt (2 * |x| + 1)) =
          |x| * (|(|x| - 1)| * (|x| + 1)) * (Real.sqrt (2 * |x| + 1) / Real.sqrt (2 * |x| + 1)) := by
        ring
      _ = |x| * |x ^ 2 - 1| := by rw [hfac, div_self hrt, mul_one]
  have hfg : Integrable (fun x : ℝ => f x * g x) (P : Measure ℝ) := by
    rw [hfg_eq]
    have hexp : (fun x : ℝ => |x| * |x ^ 2 - 1|) ≤ fun x : ℝ => |x| ^ 3 + |x| := by
      intro x
      have htri : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
        rw [abs_le]
        exact ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg x]⟩
      calc
        |x| * |x ^ 2 - 1| ≤ |x| * (x ^ 2 + 1) := mul_le_mul_of_nonneg_left htri (abs_nonneg x)
        _ = |x| * |x| ^ 2 + |x| := by rw [sq_abs]; ring
        _ = |x| ^ 3 + |x| := by ring
    refine (hP.integrable_abs_cube.add hP.integrable_abs).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact hexp x
  have hcs := sq_integral_mul_le hf2 hg2 hfg
  rw [hfg_eq] at hcs
  have hint_f : (∫ x : ℝ, f x ^ 2 ∂(P : Measure ℝ)) = 2 * (thirdAbsoluteMoment P - 1) := by
    have heq : (fun x : ℝ => f x ^ 2) =
        fun x : ℝ => 2 * |x| ^ 3 + (-3) * x ^ 2 + 1 * (1 : ℝ) := by
      ext x; rw [congrFun hf_sq_eq x]; ring
    rw [heq, integral_lin3_anchor hP.integrable_abs_cube hP.integrable_sq (integrable_const 1),
      hP.second_moment_one, integral_const, probReal_univ, smul_eq_mul]
    change 2 * thirdAbsoluteMoment P + (-3) * 1 + 1 * (1 * 1) = 2 * (thirdAbsoluteMoment P - 1)
    ring
  have hint_g : (∫ x : ℝ, g x ^ 2 ∂(P : Measure ℝ)) ≤ (thirdAbsoluteMoment P + 5 / 3) / 2 := by
    calc
      (∫ x : ℝ, g x ^ 2 ∂(P : Measure ℝ)) ≤
          ∫ x : ℝ, (18 * |x| ^ 3 + 29 * x ^ 2 + 1) / 36 ∂(P : Measure ℝ) := by
        refine integral_mono hg2 hg_dom_int fun x => ?_
        rw [congrFun hg_sq_eq x, sq_abs]
        have h := anchorImag_rat_le_cubic (abs_nonneg x)
        rw [sq_abs] at h
        exact h
      _ = (thirdAbsoluteMoment P + 5 / 3) / 2 := by
        have heq : (fun x : ℝ => (18 * |x| ^ 3 + 29 * x ^ 2 + 1) / 36) =
            fun x : ℝ => (1 / 2) * |x| ^ 3 + (29 / 36) * x ^ 2 + (1 / 36) * (1 : ℝ) := by
          ext x; ring
        rw [heq, integral_lin3_anchor hP.integrable_abs_cube hP.integrable_sq
          (integrable_const (1 : ℝ)), hP.second_moment_one, integral_const,
          probReal_univ, smul_eq_mul]
        change (1 / 2) * thirdAbsoluteMoment P + (29 / 36) * 1 + (1 / 36) * (1 * 1) = _
        ring
  have hρ1 : 0 ≤ 2 * (thirdAbsoluteMoment P - 1) := by linarith [hP.thirdAbsoluteMoment_ge_one]
  calc
    (∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ)) ^ 2 ≤
        (2 * (thirdAbsoluteMoment P - 1)) * (∫ x : ℝ, g x ^ 2 ∂(P : Measure ℝ)) := by
      rwa [hint_f] at hcs
    _ ≤ (2 * (thirdAbsoluteMoment P - 1)) * ((thirdAbsoluteMoment P + 5 / 3) / 2) :=
      mul_le_mul_of_nonneg_left hint_g hρ1
    _ = (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) := by ring

/-- **Lower real-part bound of Lemma `j:fourier:anchor` (`sections/fourier.tex`, line 1778):**
for every `StandardizedLaw P` and `u ∈ [0, π]`, `Real.cos u ≤ (marginalCharFun P u).re`. -/
theorem StandardizedLaw.re_marginalCharFun_ge_cos
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.cos u ≤ (marginalCharFun P u).re := by
  rw [re_marginalCharFun_eq_integral_cos]
  have hint_cos : Integrable (fun x : ℝ => Real.cos (u * x)) (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hint_quad : Integrable
      (fun x : ℝ => Real.cos (u * x) + (Real.sinc u / 2 * u ^ 2) * x ^ 2) (P : Measure ℝ) :=
    hint_cos.add (hP.integrable_sq.const_mul _)
  have hle : ∫ x : ℝ, (Real.cos u + (Real.sinc u / 2) * u ^ 2) ∂(P : Measure ℝ) ≤
      ∫ x : ℝ, (Real.cos (u * x) + (Real.sinc u / 2 * u ^ 2) * x ^ 2) ∂(P : Measure ℝ) := by
    refine integral_mono (integrable_const _) hint_quad fun x => ?_
    simpa [mul_pow, mul_assoc] using cos_add_sinc_mul_sq_ge hu (u * x)
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_add hint_cos (hP.integrable_sq.const_mul _),
    integral_const_mul, hP.second_moment_one, mul_one] at hle
  linarith

/-- Two-sided real-part comparison `|(marginalCharFun P u).re - cos u| ≤ (ρ - 1) u^3 / 6`
for all `u ≥ 0` (`sections/fourier.tex`, lines 1788–1790). -/
theorem StandardizedLaw.abs_re_marginalCharFun_sub_cos_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {u : ℝ} (hu : 0 ≤ u) :
    |(marginalCharFun P u).re - Real.cos u| ≤ (thirdAbsoluteMoment P - 1) * u ^ 3 / 6 := by
  rw [re_marginalCharFun_eq_integral_cos]
  have hint_cos : Integrable (fun x : ℝ => Real.cos (u * x)) (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsq1 : Integrable (fun x : ℝ => x ^ 2 - 1) (P : Measure ℝ) :=
    hP.integrable_sq.sub (integrable_const 1)
  have hident : (∫ x : ℝ, Real.cos (u * x) ∂(P : Measure ℝ)) - Real.cos u =
      ∫ x : ℝ, (Real.cos (u * |x|) - Real.cos u + (u * Real.sin u / 2) * (|x| ^ 2 - 1))
        ∂(P : Measure ℝ) := by
    have hfun : (fun x : ℝ =>
        Real.cos (u * |x|) - Real.cos u + (u * Real.sin u / 2) * (|x| ^ 2 - 1)) =
        fun x : ℝ => 1 * Real.cos (u * x) + (-Real.cos u) * (1 : ℝ) +
          (u * Real.sin u / 2) * (x ^ 2 - 1) := by
      ext x
      have hcos : Real.cos (u * |x|) = Real.cos (u * x) := by
        rw [← Real.cos_abs (u * x), abs_mul, abs_of_nonneg hu]
      rw [hcos, sq_abs]
      ring
    rw [hfun, integral_lin3_anchor hint_cos (integrable_const (1 : ℝ)) hsq1,
      integral_sub hP.integrable_sq (integrable_const 1), hP.second_moment_one,
      integral_const, probReal_univ, smul_eq_mul]
    ring
  have hint_rhs : Integrable
      (fun x : ℝ => (u ^ 3 / 12) * (2 * |x| ^ 3 - 3 * x ^ 2 + 1)) (P : Measure ℝ) := by
    have hbase : Integrable (fun x : ℝ => 2 * |x| ^ 3 - 3 * x ^ 2 + 1) (P : Measure ℝ) := by
      have heq : (fun x : ℝ => 2 * |x| ^ 3 - 3 * x ^ 2 + 1) =
          fun x : ℝ => 2 * |x| ^ 3 + (-3) * x ^ 2 + (1 : ℝ) := by
        ext x; ring
      rw [heq]
      exact ((hP.integrable_abs_cube.const_mul 2).add (hP.integrable_sq.const_mul (-3))).add
        (integrable_const 1)
    exact hbase.const_mul (u ^ 3 / 12)
  have hint_lhs : Integrable
      (fun x : ℝ => Real.cos (u * |x|) - Real.cos u + (u * Real.sin u / 2) * (|x| ^ 2 - 1))
      (P : Measure ℝ) := by
    have hfun : (fun x : ℝ =>
        Real.cos (u * |x|) - Real.cos u + (u * Real.sin u / 2) * (|x| ^ 2 - 1)) =
        fun x : ℝ => (Real.cos (u * x) + (-Real.cos u)) + (u * Real.sin u / 2) * (x ^ 2 - 1) := by
      ext x
      have hcos : Real.cos (u * |x|) = Real.cos (u * x) := by
        rw [← Real.cos_abs (u * x), abs_mul, abs_of_nonneg hu]
      rw [hcos, sq_abs]
      ring
    rw [hfun]
    exact (hint_cos.add (integrable_const _)).add
      ((hP.integrable_sq.sub (integrable_const 1)).const_mul _)
  rw [hident, ← Real.norm_eq_abs]
  calc
    ‖∫ x : ℝ, (Real.cos (u * |x|) - Real.cos u + (u * Real.sin u / 2) * (|x| ^ 2 - 1))
        ∂(P : Measure ℝ)‖ ≤
        ∫ x : ℝ, ‖Real.cos (u * |x|) - Real.cos u + (u * Real.sin u / 2) * (|x| ^ 2 - 1)‖
          ∂(P : Measure ℝ) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (u ^ 3 / 12) * (2 * |x| ^ 3 - 3 * x ^ 2 + 1) ∂(P : Measure ℝ) := by
      refine integral_mono hint_lhs.norm hint_rhs fun x => ?_
      rw [Real.norm_eq_abs]
      have hp := abs_cos_mul_sub_quad_le hu (abs_nonneg x)
      have hpoly : (u ^ 3 / 12) * (|x| - 1) ^ 2 * (2 * |x| + 1) =
          (u ^ 3 / 12) * (2 * |x| ^ 3 - 3 * x ^ 2 + 1) := by
        have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
        calc
          (u ^ 3 / 12) * (|x| - 1) ^ 2 * (2 * |x| + 1) =
              (u ^ 3 / 12) * (2 * |x| ^ 3 - 3 * |x| ^ 2 + 1) := by ring
          _ = (u ^ 3 / 12) * (2 * |x| ^ 3 - 3 * x ^ 2 + 1) := by rw [hsq]
      rwa [hpoly] at hp
    _ = (thirdAbsoluteMoment P - 1) * u ^ 3 / 6 := by
      have heq : (fun x : ℝ => 2 * |x| ^ 3 - 3 * x ^ 2 + 1) =
          fun x : ℝ => 2 * |x| ^ 3 + (-3) * x ^ 2 + 1 * (1 : ℝ) := by
        ext x; ring
      rw [integral_const_mul, heq,
        integral_lin3_anchor hP.integrable_abs_cube hP.integrable_sq (integrable_const 1),
        hP.second_moment_one, integral_const, probReal_univ, smul_eq_mul]
      change (u ^ 3 / 12) * (2 * thirdAbsoluteMoment P + (-3) * 1 + 1 * (1 * 1)) = _
      ring

/-- Upper real-part bound `(marginalCharFun P u).re ≤ cos u + (ρ - 1) u^3 / 6` for all `u ≥ 0`. -/
theorem StandardizedLaw.re_marginalCharFun_le_cos_add_of_nonneg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {u : ℝ} (hu : 0 ≤ u) :
    (marginalCharFun P u).re ≤ Real.cos u + (thirdAbsoluteMoment P - 1) * u ^ 3 / 6 := by
  linarith [(abs_le.mp (hP.abs_re_marginalCharFun_sub_cos_le hu)).2]

/-- **Upper real-part bound of Lemma `j:fourier:anchor` (`sections/fourier.tex`, line 1778):**
for every `StandardizedLaw P` and `u ∈ [0, π]`,
`(marginalCharFun P u).re ≤ Real.cos u + (thirdAbsoluteMoment P - 1) * u ^ 3 / 6`. -/
theorem StandardizedLaw.re_marginalCharFun_le_cos_add
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    (marginalCharFun P u).re ≤ Real.cos u + (thirdAbsoluteMoment P - 1) * u ^ 3 / 6 :=
  hP.re_marginalCharFun_le_cos_add_of_nonneg hu.1

/-- **Imaginary-part bound of Lemma `j:fourier:anchor` (`sections/fourier.tex`, line 1779):**
for every `StandardizedLaw P` and all `u ∈ ℝ`,
`(marginalCharFun P u).im ^ 2 ≤ (u ^ 6 / 36) * (thirdAbsoluteMoment P - 1) *
  (thirdAbsoluteMoment P + 5 / 3)`. -/
theorem StandardizedLaw.im_marginalCharFun_sq_le_anchor
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (u : ℝ) :
    (marginalCharFun P u).im ^ 2 ≤
      (u ^ 6 / 36) * (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) := by
  have him_abs : |(marginalCharFun P u).im| ≤
      (|u| ^ 3 / 6) * ∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ) := by
    rw [im_marginalCharFun_eq_integral_sin]
    have hint_sin : Integrable (fun x : ℝ => Real.sin (u * x)) (P : Measure ℝ) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hint_lin : Integrable (fun x : ℝ => x * Real.sin u) (P : Measure ℝ) :=
      hP.integrable_id.mul_const _
    have hzero : ∫ x : ℝ, x * Real.sin u ∂(P : Measure ℝ) = 0 := by
      rw [integral_mul_const, hP.mean_zero, zero_mul]
    have heq : (∫ x : ℝ, Real.sin (u * x) ∂(P : Measure ℝ)) =
        ∫ x : ℝ, (Real.sin (u * x) - x * Real.sin u) ∂(P : Measure ℝ) := by
      rw [integral_sub hint_sin hint_lin, hzero, sub_zero]
    have hint_rhs : Integrable (fun x : ℝ => |x| * |x ^ 2 - 1|) (P : Measure ℝ) := by
      refine (hP.integrable_abs_cube.add hP.integrable_abs).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      have htri : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
        rw [abs_le]
        exact ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg x]⟩
      calc
        |x| * |x ^ 2 - 1| ≤ |x| * (x ^ 2 + 1) := mul_le_mul_of_nonneg_left htri (abs_nonneg x)
        _ = |x| * |x| ^ 2 + |x| := by rw [sq_abs]; ring
        _ = |x| ^ 3 + |x| := by ring
    rw [heq, ← Real.norm_eq_abs]
    calc
      ‖∫ x : ℝ, (Real.sin (u * x) - x * Real.sin u) ∂(P : Measure ℝ)‖ ≤
          ∫ x : ℝ, ‖Real.sin (u * x) - x * Real.sin u‖ ∂(P : Measure ℝ) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (|u| ^ 3 / 6) * (|x| * |x ^ 2 - 1|) ∂(P : Measure ℝ) := by
        refine integral_mono (hint_sin.sub hint_lin).norm (hint_rhs.const_mul _) fun x => ?_
        rw [Real.norm_eq_abs]
        simpa [mul_assoc] using abs_sin_mul_sub_mul_sin_le u x
      _ = (|u| ^ 3 / 6) * ∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ) :=
        integral_const_mul _ _
  have hsq : (marginalCharFun P u).im ^ 2 ≤
      (|u| ^ 3 / 6) ^ 2 * (∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ)) ^ 2 := by
    rw [← sq_abs ((marginalCharFun P u).im), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) him_abs 2
  have hu6 : (|u| ^ 3 / 6) ^ 2 = u ^ 6 / 36 := by
    have hpow : (|u| ^ 3) ^ 2 = u ^ 6 := by
      calc
        (|u| ^ 3) ^ 2 = (|u| ^ 2) ^ 3 := by ring
        _ = u ^ 6 := by rw [sq_abs]; ring
    calc
      (|u| ^ 3 / 6) ^ 2 = (|u| ^ 3) ^ 2 / 36 := by ring
      _ = u ^ 6 / 36 := by rw [hpow]
  calc
    (marginalCharFun P u).im ^ 2 ≤
        (u ^ 6 / 36) * (∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ)) ^ 2 := by
      rwa [hu6] at hsq
    _ ≤ (u ^ 6 / 36) * ((thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3)) :=
      mul_le_mul_of_nonneg_left hP.sq_integral_abs_mul_abs_sq_sub_one_le (by positivity)
    _ = (u ^ 6 / 36) * (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) := by ring

/-- **Lemma `j:fourier:anchor` (`sections/fourier.tex`, lines 1775–1781):**
complete anchored characteristic-function bounds on `[0, π]`. -/
theorem StandardizedLaw.anchored_marginalCharFun
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.cos u ≤ (marginalCharFun P u).re ∧
      (marginalCharFun P u).re ≤ Real.cos u + (thirdAbsoluteMoment P - 1) * u ^ 3 / 6 ∧
      (marginalCharFun P u).im ^ 2 ≤
        (u ^ 6 / 36) * (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) :=
  ⟨hP.re_marginalCharFun_ge_cos hu, hP.re_marginalCharFun_le_cos_add hu,
    hP.im_marginalCharFun_sq_le_anchor u⟩

/-- Zero-frequency skewness corollary of `C11` (`sections/fourier.tex`, line 1849):
`thirdSignedMoment P ^ 2 ≤ (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3)`. -/
theorem StandardizedLaw.thirdSignedMoment_sq_le_anchor
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    thirdSignedMoment P ^ 2 ≤
      (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) := by
  have habs : |thirdSignedMoment P| ≤ ∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ) := by
    have heq : thirdSignedMoment P = ∫ x : ℝ, (x ^ 3 - x) ∂(P : Measure ℝ) := by
      rw [integral_sub hP.integrable_cube hP.integrable_id, hP.mean_zero, sub_zero]
      rfl
    have hint_rhs : Integrable (fun x : ℝ => |x| * |x ^ 2 - 1|) (P : Measure ℝ) := by
      have hfun : (fun x : ℝ => |x| * |x ^ 2 - 1|) = fun x : ℝ => |x ^ 3 - x| := by
        ext x
        rw [← abs_mul]
        congr 1; ring
      rw [hfun]
      exact (hP.integrable_cube.sub hP.integrable_id).abs
    rw [heq, ← Real.norm_eq_abs]
    calc
      ‖∫ x : ℝ, (x ^ 3 - x) ∂(P : Measure ℝ)‖ ≤ ∫ x : ℝ, ‖x ^ 3 - x‖ ∂(P : Measure ℝ) :=
        norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ) := by
        congr 1; ext x
        rw [Real.norm_eq_abs, ← abs_mul]
        congr 1; ring
  calc
    thirdSignedMoment P ^ 2 = |thirdSignedMoment P| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ x : ℝ, |x| * |x ^ 2 - 1| ∂(P : Measure ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) :=
      hP.sq_integral_abs_mul_abs_sq_sub_one_le

/-- Real-part comparison envelope bound on `[0, π]` (`sections/fourier.tex`, line 1854):
under `thirdAbsoluteMoment P ≤ r`, `|(marginalCharFun P u).re - exp(-u^2 / 2)| ≤ compensatedRealGapA r u`. -/
theorem StandardizedLaw.abs_re_marginalCharFun_sub_exp_le_compensatedRealGapA
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {u r : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) (hr : thirdAbsoluteMoment P ≤ r) :
    |(marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)| ≤ compensatedRealGapA r u := by
  have hlo := hP.re_marginalCharFun_ge_cos hu
  have hhi : (marginalCharFun P u).re ≤ Real.cos u + (r - 1) * u ^ 3 / 6 := by
    have h1 := hP.re_marginalCharFun_le_cos_add hu
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu.1 3
    have hmono : (thirdAbsoluteMoment P - 1) * u ^ 3 / 6 ≤ (r - 1) * u ^ 3 / 6 := by
      have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hr 1) hu3
      linarith
    linarith
  unfold compensatedRealGapA
  rw [abs_le]
  have hmax1 : Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2) ≤
      max |Real.cos u - Real.exp (-u ^ 2 / 2)|
        |Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2)| :=
    (le_abs_self _).trans (le_max_right _ _)
  have hmax2 : -(Real.cos u - Real.exp (-u ^ 2 / 2)) ≤
      max |Real.cos u - Real.exp (-u ^ 2 / 2)|
        |Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2)| :=
    (neg_le_abs _).trans (le_max_left _ _)
  exact ⟨by linarith, by linarith⟩

end BerryEsseen
