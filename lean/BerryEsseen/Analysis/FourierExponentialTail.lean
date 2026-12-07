module

public import BerryEsseen.Analysis.FourierRemainderDefinitions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponential-Integral Tail Bound (`j:fourier:tail`), Certificates `C18`–`C20`, and Floor Monotonicity

This module formalizes the scalar exponential-tail and floor-monotonicity infrastructure for the
complete high-frequency Fourier estimate (`sections/fourier.tex`, lines 2107–2168 and 2204–2210):

1. **Polynomial certificates (`C18`, `C19`, `C20`):**
   - `certFourierHighTailGram` (`C18`, `CERT-FOURIER-HIGH-TAIL-GRAM`):
     `(x + 1) * (2 * x + 6) - (x + 2) ^ 2 = x ^ 2 + 4 * x + 2`.
   - `certFourierHighChord` (`C19`, `CERT-FOURIER-HIGH-CHORD`):
     `highQuadC M u - highChordCq M - highChordSlope M * (u - 1 / 4) =
       (M + 3) * (u - 1 / 4) * (81 / 100 - u) / 24`.
   - `certAtlasA12HighZeroPiece` (`C20`, `CERT-ATLAS-A12-HIGH-ZERO-PIECE`):
     `0 < 2 * x ^ 4 + 13 * x ^ 3 + 22 * x ^ 2 + 10 * x - 4` (with explicit margin `≥ 11 / 128`)
     for all `1 / 4 ≤ x`.

2. **Half-line power/Gaussian integrals and `j:fourier:tail` (`sections/fourier.tex`, eq. 2140–2158):**
   - `integral_Ioi_inv_cube` (`∫_{b}^{∞} t^{-3} dt = 1 / (2 b^2)`) and
     `integral_Ioi_mul_exp_neg_mul_sq` (`∫_{b}^{∞} t e^{-c t^2} dt = e^{-c b^2} / (2 c)`).
   - `integrableOn_exp_div_cube` and `sqrt_mul_integral_exp_div_cube_le_rationalL` (`j:fourier:tail`):
     for `0 < v`, `0 < a`, `0 < b`, and `x = v * a * b ^ 2`,
     `√v * ∫_{b}^{∞} e^{-v a t^2} / t^3 dt ≤ (√v * e^{-x} / (2 b^2)) * highTailRationalL x`.

3. **Floor monotonicity (`sections/fourier.tex`, lines 2204–2209):**
   - Positivity and strict antitonicity of `highTailRationalL` on `[0, ∞)` (hence `(0, ∞)`).
   - Antitonicity of `v ↦ √v * e^{-v c'}` on `[N, ∞)` when `0 < N` and `1 ≤ 2 * N * c'`.
   - Antitonicity of `v ↦ e^{-v c'} / √v` and `v ↦ 1 / v` on `[N, ∞)` for `0 < N`, `0 ≤ c'`.
   - Strict antitonicity of `x ↦ √x * e^{-x} * highTailRationalL x` on `[1 / 4, ∞)` via `C20`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace BerryEsseen

/-! ## 1. Algebraic and positivity certificates `C18`, `C19`, and `C20` -/

/-- `CERT-FOURIER-HIGH-TAIL-GRAM` (`C18`, anchor `j:fourier:tail`, `sections/fourier.tex`, line 2159):
exact `2 × 2` Gram-determinant identity for the exponential-tail rational majorant denominator
`D(x) = x^2 + 4 x + 2`. -/
theorem certFourierHighTailGram (x : ℝ) :
    (x + 1) * (2 * x + 6) - (x + 2) ^ 2 = x ^ 2 + 4 * x + 2 := by
  ring

/-- `CERT-FOURIER-HIGH-CHORD` (`C19`, anchor `j:fourier:high`, `sections/fourier.tex`, line 2168):
exact chord decomposition of the concave quadratic exponent `highQuadC M u` across `[1/4, 81/100]`. -/
theorem certFourierHighChord (M u : ℝ) :
    highQuadC M u - highChordCq M - highChordSlope M * (u - 1 / 4) =
      (M + 3) * (u - 1 / 4) * (81 / 100 - u) / 24 := by
  unfold highQuadC highChordCq highChordSlope
  ring

/-- Quantitative margin `11 / 128 ≤ 2 x^4 + 13 x^3 + 22 x^2 + 10 x - 4` for `1 / 4 ≤ x`
(`CERT-ATLAS-A12-HIGH-ZERO-PIECE`, `C20`). -/
theorem certAtlasA12HighZeroPiece_ge {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) :
    (11 / 128 : ℝ) ≤ 2 * x ^ 4 + 13 * x ^ 3 + 22 * x ^ 2 + 10 * x - 4 := by
  have hy : 0 ≤ x - 1 / 4 := sub_nonneg.mpr hx
  have hid :
      2 * x ^ 4 + 13 * x ^ 3 + 22 * x ^ 2 + 10 * x - 4 =
        11 / 128 + 2 * (x - 1 / 4) ^ 4 + 15 * (x - 1 / 4) ^ 3 +
          (65 / 2) * (x - 1 / 4) ^ 2 + (377 / 16) * (x - 1 / 4) := by
    ring
  rw [hid]
  have hrest :
      0 ≤ 2 * (x - 1 / 4) ^ 4 + 15 * (x - 1 / 4) ^ 3 +
        (65 / 2) * (x - 1 / 4) ^ 2 + (377 / 16) * (x - 1 / 4) := by
    positivity
  linarith

/-- `CERT-ATLAS-A12-HIGH-ZERO-PIECE` (`C20`, anchor `j:fourier:high`, `sections/fourier.tex`,
line 2209): strict positivity of the numerator polynomial in `-(√x e^{-x} L(x))'` on `[1/4, ∞)`. -/
theorem certAtlasA12HighZeroPiece {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) :
    0 < 2 * x ^ 4 + 13 * x ^ 3 + 22 * x ^ 2 + 10 * x - 4 :=
  lt_of_lt_of_le (by norm_num) (certAtlasA12HighZeroPiece_ge hx)

/-! ## 2. Half-line inverse-cube and Gaussian tail integrals -/

/-- Integrability of `t ↦ 1 / t^3` on `(b, ∞)` for `0 < b`. -/
theorem integrableOn_inv_cube_Ioi {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => 1 / t ^ 3) (Set.Ioi b) := by
  have hr : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi b) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hb
  refine hr.congr_fun (fun t ht => ?_) measurableSet_Ioi
  dsimp only
  have ht_pos : 0 < t := hb.trans ht
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
    one_div]

/-- Integrability of `t ↦ 1 / t^2` on `(b, ∞)` for `0 < b`. -/
private theorem integrableOn_inv_sq_Ioi {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Set.Ioi b) := by
  have hr : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi b) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb
  refine hr.congr_fun (fun t ht => ?_) measurableSet_Ioi
  dsimp only
  have ht_pos : 0 < t := hb.trans ht
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
    one_div]

/-- Exact inverse-cube tail integral `∫_{b}^{∞} (1 / t^3) dt = 1 / (2 b^2)` for `0 < b`. -/
theorem integral_Ioi_inv_cube {b : ℝ} (hb : 0 < b) :
    (∫ t in Set.Ioi b, 1 / t ^ 3) = 1 / (2 * b ^ 2) := by
  let F : ℝ → ℝ := fun t => -(1 / (2 * t ^ 2))
  let F' : ℝ → ℝ := fun t => 1 / t ^ 3
  have hderiv : ∀ t ∈ Set.Ici b, HasDerivAt F (F' t) t := by
    intro t ht
    have ht_pos : 0 < t := hb.trans_le ht
    have ht0 : t ≠ 0 := ht_pos.ne'
    have h1 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (2 : ℝ) using 1
      dsimp; ring
    convert (h1.inv (by positivity : 2 * t ^ 2 ≠ 0)).neg using 1
    · funext y; dsimp [F]; ring
    · dsimp [F']; field_simp [ht0]; ring
  have hF_int : IntegrableOn F (Set.Ioi b) := by
    have h : IntegrableOn (fun t : ℝ => (-1 / 2 : ℝ) * (1 / t ^ 2)) (Set.Ioi b) :=
      (integrableOn_inv_sq_Ioi hb).const_mul (-1 / 2 : ℝ)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [F]; ring
  have hF'_int : IntegrableOn F' (Set.Ioi b) := integrableOn_inv_cube_Ioi hb
  have htend : Tendsto F atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht => hderiv t (le_of_lt ht)) hF'_int hF_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int htend
  simpa [F, F'] using hftc

/-- Integrability of `t^k * exp(-c * t^2)` on `(b, ∞)` for `0 < c`, `0 ≤ b`, and `k : ℕ`. -/
theorem integrableOn_pow_mul_exp_neg_mul_sq_Ioi (k : ℕ) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-c * t ^ 2)) (Set.Ioi b) := by
  have h0 : IntegrableOn (fun t : ℝ => t ^ (k : ℝ) * Real.exp (-c * t ^ 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hc (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hcongr : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-c * t ^ 2)) (Set.Ioi (0 : ℝ)) := by
    refine h0.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]
  exact hcongr.mono_set (Set.Ioi_subset_Ioi hb)

/-- Derivative of `t ↦ exp(-c * t^2)`. -/
theorem hasDerivAt_exp_neg_mul_sq (c t : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-c * y ^ 2)) (-2 * c * t * Real.exp (-c * t ^ 2)) t := by
  have hinner : HasDerivAt (fun y : ℝ => -c * y ^ 2) (-2 * c * t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (-c) using 1
    ring
  convert hinner.exp using 1
  ring

/-- Exact first-moment Gaussian tail integral `∫_{b}^{∞} t * exp(-c * t^2) dt = exp(-c * b^2) / (2 c)`
for `0 < c` and `0 ≤ b`. -/
theorem integral_Ioi_mul_exp_neg_mul_sq {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    (∫ t in Set.Ioi b, t * Real.exp (-c * t ^ 2)) = Real.exp (-c * b ^ 2) / (2 * c) := by
  let F : ℝ → ℝ := fun t => -Real.exp (-c * t ^ 2) / (2 * c)
  let F' : ℝ → ℝ := fun t => t * Real.exp (-c * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici b, HasDerivAt F (F' t) t := by
    intro t _
    have hneg : HasDerivAt (fun y : ℝ => -Real.exp (-c * y ^ 2))
        (-(-2 * c * t * Real.exp (-c * t ^ 2))) t :=
      (hasDerivAt_exp_neg_mul_sq c t).neg
    convert hneg.div_const (2 * c) using 1
    dsimp [F']
    field_simp [hc.ne']
  have hF_int : IntegrableOn F (Set.Ioi b) := by
    have h0 : IntegrableOn (fun t : ℝ => (-1 / (2 * c)) * (t ^ 0 * Real.exp (-c * t ^ 2)))
        (Set.Ioi b) :=
      (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 0 hc hb).const_mul (-1 / (2 * c))
    refine h0.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [F]; ring
  have hF'_int : IntegrableOn F' (Set.Ioi b) :=
    (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1 hc hb).congr_fun
      (fun t _ => by dsimp [F']; ring) measurableSet_Ioi
  have htend : Tendsto F atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht => hderiv t (le_of_lt ht)) hF'_int hF_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int htend
  change (∫ t in Set.Ioi b, F' t) = Real.exp (-c * b ^ 2) / (2 * c)
  rw [hftc]
  dsimp [F]
  ring

/-! ## 3. Exponential-integral tail bound `j:fourier:tail` (`sections/fourier.tex`, eq. 2140–2158) -/

/-- Integrability of `t ↦ exp(-c * t^2) / t^3` on `(b, ∞)` for `0 < c` and `0 < b`. -/
theorem integrableOn_exp_neg_mul_sq_div_cube {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t ^ 2) / t ^ 3) (Set.Ioi b) := by
  have hdom := (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 0 hc hb.le).const_mul (1 / b ^ 3)
  have hm : Measurable (fun t : ℝ => Real.exp (-c * t ^ 2) / t ^ 3) := by measurability
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hbt : b ≤ t := le_of_lt ht
  have ht_pos : 0 < t := hb.trans ht
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos ht_pos 3))]
  simp only [pow_zero, one_mul]
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [one_div]
  gcongr

/-- Integrability of `t ↦ exp(-v * a * t^2) / t^3` on `(b, ∞)` for `0 < v`, `0 < a`, `0 < b`
(`j:fourier:tail`). -/
theorem integrableOn_exp_div_cube {v a b : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => Real.exp (-v * a * t ^ 2) / t ^ 3) (Set.Ioi b) := by
  have h := integrableOn_exp_neg_mul_sq_div_cube (mul_pos hv ha) hb
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  congr 2
  ring

/-- Helper: integrability of `(a₁ * t^2 + a₀)^k * exp(-c * t^2)` on `(b, ∞)` (`0 < c`, `0 ≤ b`). -/
private theorem integrableOn_affine_sq_pow_mul_exp (a₁ a₀ : ℝ) (k : ℕ) {c b : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ => (a₁ * t ^ 2 + a₀) ^ k * Real.exp (-c * t ^ 2)) (Set.Ioi b) := by
  have hexp :
      (fun t : ℝ => (a₁ * t ^ 2 + a₀) ^ k * Real.exp (-c * t ^ 2)) =
        fun t : ℝ =>
          ∑ i ∈ Finset.range (k + 1),
            (a₁ ^ i * a₀ ^ (k - i) * (k.choose i : ℝ)) *
              (t ^ (2 * i) * Real.exp (-c * t ^ 2)) := by
    funext t
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul]
    ring
  rw [hexp]
  exact integrable_finsetSum _ fun i _ =>
    (integrableOn_pow_mul_exp_neg_mul_sq_Ioi (2 * i) hc hb).const_mul _

/-- Cubic antiderivative polynomial `M(x, u)` solving `M(x, u) - ∂_u M(x, u) =
2 D (x + 4 - u) - (x + u) (x + 4 - u)^2` with `M(x, 0) = (x + 3) D` where `D = x^2 + 4 x + 2`,
encoding integration by parts and the Cauchy–Schwarz square
`D - (x + u)(x + 4 - u) = u^2 - 4 u + 2` in Lemma `j:fourier:tail`
(`sections/fourier.tex`, lines 2144–2158). -/
private def tailCubicM (x u : ℝ) : ℝ :=
  -u ^ 3 + (x + 5) * u ^ 2 - (x ^ 2 + 6 * x + 10) * u + (x + 3) * (x ^ 2 + 4 * x + 2)

private def tailDerivCubicM (x u : ℝ) : ℝ :=
  -3 * u ^ 2 + 2 * (x + 5) * u - (x ^ 2 + 6 * x + 10)

private theorem hasDerivAt_tailCubicM (x u : ℝ) :
    HasDerivAt (tailCubicM x) (tailDerivCubicM x u) u := by
  unfold tailCubicM tailDerivCubicM
  have h3 : HasDerivAt (fun y : ℝ => -y ^ 3) (-3 * u ^ 2) u := by
    have hp := (hasDerivAt_id' u).pow 3
    convert hp.neg using 1
    dsimp; ring
  have h2 : HasDerivAt (fun y : ℝ => (x + 5) * y ^ 2) (2 * (x + 5) * u) u := by
    convert ((hasDerivAt_id' u).pow 2).const_mul (x + 5) using 1
    dsimp; ring
  have h1 : HasDerivAt (fun y : ℝ => (x ^ 2 + 6 * x + 10) * y) (x ^ 2 + 6 * x + 10) u := by
    simpa using (hasDerivAt_id' u).const_mul (x ^ 2 + 6 * x + 10)
  exact ((h3.add h2).sub h1).add_const ((x + 3) * (x ^ 2 + 4 * x + 2))

/-- Core unscaled exponential-tail bound: for `0 < c` and `0 < b` with `x = c * b^2`,
`∫_{b}^{∞} exp(-c t^2) / t^3 dt ≤ (exp(-x) / (2 b^2)) * highTailRationalL x`. -/
theorem integral_exp_neg_mul_sq_div_cube_le_rationalL {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    (∫ t in Set.Ioi b, Real.exp (-c * t ^ 2) / t ^ 3) ≤
      (Real.exp (-c * b ^ 2) / (2 * b ^ 2)) * highTailRationalL (c * b ^ 2) := by
  set x : ℝ := c * b ^ 2
  have hx : 0 < x := by positivity
  set D : ℝ := x ^ 2 + 4 * x + 2
  have hD : 0 < D := by positivity
  let u : ℝ → ℝ := fun t => c * t ^ 2 - x
  let Ψ : ℝ → ℝ := fun t =>
    -Real.exp (-c * t ^ 2) / (2 * t ^ 2) +
      (c / (2 * D ^ 2)) * tailCubicM x (u t) * Real.exp (-c * t ^ 2)
  let rem : ℝ → ℝ := fun t =>
    c * Real.exp (-c * t ^ 2) * ((u t) ^ 2 - 4 * u t + 2) ^ 2 / (t * D ^ 2)
  let Ψ' : ℝ → ℝ := fun t => Real.exp (-c * t ^ 2) / t ^ 3 + rem t
  have hderiv : ∀ t ∈ Set.Ici b, HasDerivAt Ψ (Ψ' t) t := by
    intro t ht
    have ht_pos : 0 < t := hb.trans_le ht
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hu : HasDerivAt u (2 * c * t) t := by
      unfold u
      convert (((hasDerivAt_id' t).pow 2).const_mul c).sub_const x using 1
      dsimp; ring
    have hM : HasDerivAt (fun y : ℝ => tailCubicM x (u y))
        (tailDerivCubicM x (u t) * (2 * c * t)) t :=
      (hasDerivAt_tailCubicM x (u t)).comp t hu
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-c * y ^ 2))
        (-2 * c * t * Real.exp (-c * t ^ 2)) t := hasDerivAt_exp_neg_mul_sq c t
    have hterm1 : HasDerivAt (fun y : ℝ => -Real.exp (-c * y ^ 2) / (2 * y ^ 2))
        ((1 / t ^ 3 + c / t) * Real.exp (-c * t ^ 2)) t := by
      have hneg_exp : HasDerivAt (fun y : ℝ => -Real.exp (-c * y ^ 2))
          (2 * c * t * Real.exp (-c * t ^ 2)) t := by
        convert hexp.neg using 1; ring
      have hden : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * t) t := by
        convert ((hasDerivAt_id' t).pow 2).const_mul (2 : ℝ) using 1
        dsimp; ring
      convert hneg_exp.div hden (by positivity) using 1
      field_simp [ht0]
      ring
    have hterm2 : HasDerivAt
        (fun y : ℝ => (c / (2 * D ^ 2)) * tailCubicM x (u y) * Real.exp (-c * y ^ 2))
        ((c / (2 * D ^ 2)) *
          (tailDerivCubicM x (u t) * (2 * c * t) * Real.exp (-c * t ^ 2) +
            tailCubicM x (u t) * (-2 * c * t * Real.exp (-c * t ^ 2)))) t := by
      have hm := (hM.const_mul (c / (2 * D ^ 2))).mul hexp
      convert hm using 1
      ring
    convert hterm1.add hterm2 using 1
    dsimp [Ψ', rem, u, D]
    unfold tailCubicM tailDerivCubicM
    field_simp [ht0, hD.ne']
    ring
  have hΨ_int : IntegrableOn Ψ (Set.Ioi b) := by
    have h1 : IntegrableOn (fun t : ℝ => -Real.exp (-c * t ^ 2) / (2 * t ^ 2)) (Set.Ioi b) := by
      have hdom := (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 0 hc hb.le).const_mul (1 / (2 * b ^ 2))
      have hm : Measurable (fun t : ℝ => -Real.exp (-c * t ^ 2) / (2 * t ^ 2)) := by measurability
      refine hdom.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hbt : b ≤ t := le_of_lt ht
      have ht_pos : 0 < t := hb.trans ht
      rw [Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_pos (div_pos (Real.exp_pos _) (by positivity))]
      simp only [pow_zero, one_mul]
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [one_div]
      gcongr
    have h2 : IntegrableOn
        (fun t : ℝ => (c / (2 * D ^ 2)) * tailCubicM x (u t) * Real.exp (-c * t ^ 2))
        (Set.Ioi b) := by
      have hu3 := integrableOn_affine_sq_pow_mul_exp c (-x) 3 hc hb.le
      have hu2 := integrableOn_affine_sq_pow_mul_exp c (-x) 2 hc hb.le
      have hu1 := integrableOn_affine_sq_pow_mul_exp c (-x) 1 hc hb.le
      have hu0 := integrableOn_affine_sq_pow_mul_exp c (-x) 0 hc hb.le
      have hcomb : IntegrableOn _ (Set.Ioi b) :=
        ((((hu3.neg).add (hu2.const_mul (x + 5))).sub
          (hu1.const_mul (x ^ 2 + 6 * x + 10))).add
          (hu0.const_mul ((x + 3) * (x ^ 2 + 4 * x + 2)))).const_mul (c / (2 * D ^ 2))
      refine hcomb.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp [u]
      unfold tailCubicM
      ring
    exact h1.add h2
  have hrem_int : IntegrableOn rem (Set.Ioi b) := by
    have hpoly : IntegrableOn
        (fun t : ℝ => (((u t) ^ 2 - 4 * u t + 2) ^ 2 * Real.exp (-c * t ^ 2)))
        (Set.Ioi b) := by
      have hu4 := integrableOn_affine_sq_pow_mul_exp c (-x) 4 hc hb.le
      have hu3 := integrableOn_affine_sq_pow_mul_exp c (-x) 3 hc hb.le
      have hu2 := integrableOn_affine_sq_pow_mul_exp c (-x) 2 hc hb.le
      have hu1 := integrableOn_affine_sq_pow_mul_exp c (-x) 1 hc hb.le
      have hu0 := integrableOn_affine_sq_pow_mul_exp c (-x) 0 hc hb.le
      have hcomb : IntegrableOn _ (Set.Ioi b) :=
        ((((hu4.sub (hu3.const_mul 8)).add (hu2.const_mul 20)).sub
          (hu1.const_mul 16)).add (hu0.const_mul 4))
      refine hcomb.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp [u]
      ring
    have hdom := hpoly.const_mul (c / (b * D ^ 2))
    have hm : Measurable rem := by unfold rem; measurability
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hbt : b ≤ t := le_of_lt ht
    have ht_pos : 0 < t := hb.trans ht
    have hrem_nn : 0 ≤ rem t := by
      dsimp [rem]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hrem_nn]
    dsimp [rem]
    have hle : 1 / (t * D ^ 2) ≤ 1 / (b * D ^ 2) := by gcongr
    have hrew1 :
        c * Real.exp (-c * t ^ 2) * ((u t) ^ 2 - 4 * u t + 2) ^ 2 / (t * D ^ 2) =
          (c * (((u t) ^ 2 - 4 * u t + 2) ^ 2 * Real.exp (-c * t ^ 2))) *
            (1 / (t * D ^ 2)) := by ring
    have hrew2 :
        c / (b * D ^ 2) * (((u t) ^ 2 - 4 * u t + 2) ^ 2 * Real.exp (-c * t ^ 2)) =
          (c * (((u t) ^ 2 - 4 * u t + 2) ^ 2 * Real.exp (-c * t ^ 2))) *
            (1 / (b * D ^ 2)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hmain_int : IntegrableOn (fun t : ℝ => Real.exp (-c * t ^ 2) / t ^ 3) (Set.Ioi b) :=
    integrableOn_exp_neg_mul_sq_div_cube hc hb
  have hΨ'_int : IntegrableOn Ψ' (Set.Ioi b) := hmain_int.add hrem_int
  have htend : Tendsto Ψ atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht => hderiv t (le_of_lt ht)) hΨ'_int hΨ_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hΨ'_int htend
  have hmono :
      (∫ t in Set.Ioi b, Real.exp (-c * t ^ 2) / t ^ 3) ≤ ∫ t in Set.Ioi b, Ψ' t := by
    refine setIntegral_mono_on hmain_int hΨ'_int measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := hb.trans ht
    have hrem_nn : 0 ≤ rem t := by dsimp [rem]; positivity
    dsimp [Ψ']
    linarith
  have hb_eval :
      0 - Ψ b = (Real.exp (-c * b ^ 2) / (2 * b ^ 2)) * highTailRationalL x := by
    dsimp [Ψ, u]
    have hub : c * b ^ 2 - x = 0 := sub_self _
    rw [hub]
    unfold tailCubicM highTailRationalL
    change 0 - (-Real.exp (-c * b ^ 2) / (2 * b ^ 2) +
        c / (2 * D ^ 2) *
          (-(0 : ℝ) ^ 3 + (x + 5) * 0 ^ 2 - (x ^ 2 + 6 * x + 10) * 0 + (x + 3) * D) *
          Real.exp (-c * b ^ 2)) =
      Real.exp (-c * b ^ 2) / (2 * b ^ 2) * ((x + 2) / D)
    have hcx : c * b ^ 2 = x := rfl
    have hb0 : b ≠ 0 := hb.ne'
    field_simp [hb0, hD.ne']
    have hid : D - c * b ^ 2 * (x + 3) = x + 2 := by
      rw [hcx]
      dsimp [D]
      ring
    linear_combination Real.exp (-c * b ^ 2) * D * hid
  exact hmono.trans (hftc.trans hb_eval).le

/-- **Exponential-integral tail bound (`j:fourier:tail`, `sections/fourier.tex`, eq. 2140–2158):**
for `0 < v`, `0 < a`, `0 < b`, and `x = v * a * b ^ 2`,
`√v * ∫_{b}^{∞} exp(-v a t^2) / t^3 dt ≤ (√v * exp(-x) / (2 b^2)) * highTailRationalL x`. -/
theorem sqrt_mul_integral_exp_div_cube_le_rationalL {v a b : ℝ}
    (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    let x := v * a * b ^ 2
    Real.sqrt v * (∫ t in Set.Ioi b, Real.exp (-v * a * t ^ 2) / t ^ 3) ≤
      (Real.sqrt v * Real.exp (-x) / (2 * b ^ 2)) * highTailRationalL x := by
  intro x
  have hcongr :
      (∫ t in Set.Ioi b, Real.exp (-v * a * t ^ 2) / t ^ 3) =
        ∫ t in Set.Ioi b, Real.exp (-(v * a) * t ^ 2) / t ^ 3 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 2; ring
  rw [hcongr]
  have h := integral_exp_neg_mul_sq_div_cube_le_rationalL (mul_pos hv ha) hb
  have hmul := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg v)
  convert hmul using 1
  dsimp [x]
  have hexp : -(v * a) * b ^ 2 = -(v * a * b ^ 2) := by ring
  rw [hexp]
  ring

/-! ## 4. Floor-monotonicity lemmas (`sections/fourier.tex`, lines 2204–2209) -/

/-- Strict positivity `0 < highTailRationalL x` for `0 ≤ x`. -/
theorem highTailRationalL_pos {x : ℝ} (hx : 0 ≤ x) : 0 < highTailRationalL x := by
  unfold highTailRationalL
  positivity

/-- Exact derivative `L'(x) = -(x^2 + 4 x + 6) / (x^2 + 4 x + 2)^2` for `0 ≤ x`. -/
theorem hasDerivAt_highTailRationalL {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt highTailRationalL (-(x ^ 2 + 4 * x + 6) / (x ^ 2 + 4 * x + 2) ^ 2) x := by
  unfold highTailRationalL
  have hden_pos : 0 < x ^ 2 + 4 * x + 2 := by positivity
  have hnum : HasDerivAt (fun y : ℝ => y + 2) 1 x := (hasDerivAt_id' x).add_const 2
  have hden : HasDerivAt (fun y : ℝ => y ^ 2 + 4 * y + 2) (2 * x + 4) x := by
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).pow 2 using 1; dsimp; ring
    have h1 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
      simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
    exact (h2.add h1).add_const 2
  convert hnum.div hden hden_pos.ne' using 1
  ring

/-- `highTailRationalL` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_highTailRationalL : StrictAntiOn highTailRationalL (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold highTailRationalL
  have hx_nn : 0 ≤ x := hx
  have hy_nn : 0 ≤ y := hy
  have hdx : 0 < x ^ 2 + 4 * x + 2 := by positivity
  have hdy : 0 < y ^ 2 + 4 * y + 2 := by positivity
  rw [div_lt_div_iff₀ hdy hdx]
  have hid :
      (x + 2) * (y ^ 2 + 4 * y + 2) - (y + 2) * (x ^ 2 + 4 * x + 2) =
        (y - x) * (x * y + 2 * (x + y) + 6) := by
    ring
  have hpos : 0 < (y - x) * (x * y + 2 * (x + y) + 6) :=
    mul_pos (sub_pos.mpr hxy) (by positivity)
  linarith

/-- `highTailRationalL` is antitone on `[0, ∞)`. -/
theorem antitoneOn_highTailRationalL : AntitoneOn highTailRationalL (Set.Ici 0) :=
  strictAntiOn_highTailRationalL.antitoneOn

/-- `highTailRationalL` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_highTailRationalL_Ioi : StrictAntiOn highTailRationalL (Set.Ioi 0) :=
  strictAntiOn_highTailRationalL.mono Set.Ioi_subset_Ici_self

/-- `highTailRationalL` is antitone on `(0, ∞)`. -/
theorem antitoneOn_highTailRationalL_Ioi : AntitoneOn highTailRationalL (Set.Ioi 0) :=
  strictAntiOn_highTailRationalL_Ioi.antitoneOn

/-- Strict decrease of `v ↦ √v * exp(-v * c')` on `[N, ∞)` whenever `0 < N` and `1 ≤ 2 * N * c'`. -/
theorem strictAntiOn_sqrt_mul_exp_neg {N c' : ℝ} (hN : 0 < N) (hgate : 1 ≤ 2 * N * c') :
    StrictAntiOn (fun v : ℝ => Real.sqrt v * Real.exp (-v * c')) (Set.Ici N) := by
  have hc' : 0 < c' := by nlinarith
  intro u hu v hv huv
  have hu_ge : N ≤ u := hu
  have hu_pos : 0 < u := hN.trans_le hu_ge
  have hv_pos : 0 < v := hu_pos.trans huv
  have h2uc : 1 ≤ 2 * u * c' := by nlinarith
  have harg_ne : 2 * (v - u) * c' ≠ 0 := by
    have : 0 < 2 * (v - u) * c' := mul_pos (mul_pos (by norm_num) (sub_pos.mpr huv)) hc'
    exact this.ne'
  have hexp_lt : 1 + 2 * (v - u) * c' < Real.exp (2 * (v - u) * c') := by
    linarith [Real.add_one_lt_exp harg_ne]
  have hv_le : v ≤ u * (1 + 2 * (v - u) * c') := by
    have hdiff : 0 ≤ v - u := (sub_pos.mpr huv).le
    nlinarith
  have hv_lt : v < u * Real.exp (2 * (v - u) * c') :=
    hv_le.trans_lt (mul_lt_mul_of_pos_left hexp_lt hu_pos)
  have hsq_lt :
      (Real.sqrt v * Real.exp (-v * c')) ^ 2 < (Real.sqrt u * Real.exp (-u * c')) ^ 2 := by
    have hlhs : (Real.sqrt v * Real.exp (-v * c')) ^ 2 = v * Real.exp (-2 * v * c') := by
      rw [mul_pow, Real.sq_sqrt hv_pos.le, sq, ← Real.exp_add]
      congr 2; ring
    have hrhs : (Real.sqrt u * Real.exp (-u * c')) ^ 2 = u * Real.exp (-2 * u * c') := by
      rw [mul_pow, Real.sq_sqrt hu_pos.le, sq, ← Real.exp_add]
      congr 2; ring
    rw [hlhs, hrhs]
    have hmul := mul_lt_mul_of_pos_right hv_lt (Real.exp_pos (-2 * v * c'))
    have hrw :
        u * Real.exp (2 * (v - u) * c') * Real.exp (-2 * v * c') =
          u * Real.exp (-2 * u * c') := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rwa [hrw] at hmul
  have hnn_v : 0 ≤ Real.sqrt v * Real.exp (-v * c') := by positivity
  have hnn_u : 0 ≤ Real.sqrt u * Real.exp (-u * c') := by positivity
  nlinarith

/-- Antitonicity of `v ↦ √v * exp(-v * c')` on `[N, ∞)` whenever `0 < N` and `1 ≤ 2 * N * c'`
(so `1 < 2 * N * c'` suffices). -/
theorem antitoneOn_sqrt_mul_exp_neg {N c' : ℝ} (hN : 0 < N) (hgate : 1 ≤ 2 * N * c') :
    AntitoneOn (fun v : ℝ => Real.sqrt v * Real.exp (-v * c')) (Set.Ici N) :=
  (strictAntiOn_sqrt_mul_exp_neg hN hgate).antitoneOn

/-- Antitonicity of `v ↦ exp(-v * c') / √v` on `[N, ∞)` for `0 < N` and `0 ≤ c'`. -/
theorem antitoneOn_exp_neg_div_sqrt {N c' : ℝ} (hN : 0 < N) (hc' : 0 ≤ c') :
    AntitoneOn (fun v : ℝ => Real.exp (-v * c') / Real.sqrt v) (Set.Ici N) := by
  intro u hu v _ huv
  have hu_pos : 0 < u := hN.trans_le hu
  have hexp : Real.exp (-v * c') ≤ Real.exp (-u * c') :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsqrt : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
  exact div_le_div₀ (Real.exp_pos _).le hexp (Real.sqrt_pos.mpr hu_pos) hsqrt

/-- Antitonicity of `v ↦ 1 / v` on `[N, ∞)` for `0 < N`. -/
theorem antitoneOn_one_div {N : ℝ} (hN : 0 < N) :
    AntitoneOn (fun v : ℝ => 1 / v) (Set.Ici N) := by
  intro u hu v _ huv
  have hu_pos : 0 < u := hN.trans_le hu
  exact one_div_le_one_div_of_le hu_pos huv

/-- Exact derivative of `x ↦ √x * exp(-x) * highTailRationalL x` for `0 < x`, exhibiting the
certificate polynomial of `C20` (`CERT-ATLAS-A12-HIGH-ZERO-PIECE`). -/
theorem hasDerivAt_sqrt_mul_exp_mul_highTailRationalL {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.sqrt y * Real.exp (-y) * highTailRationalL y)
      (-(2 * x ^ 4 + 13 * x ^ 3 + 22 * x ^ 2 + 10 * x - 4) * Real.exp (-x) /
        (2 * Real.sqrt x * (x ^ 2 + 4 * x + 2) ^ 2)) x := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    have hn : HasDerivAt (fun y : ℝ => -y) (-1) x := by
      convert (hasDerivAt_id' x).const_mul (-1 : ℝ) using 1
      · funext y; ring
      · ring
    convert hn.exp using 1
    ring
  have hL : HasDerivAt highTailRationalL (-(x ^ 2 + 4 * x + 6) / (x ^ 2 + 4 * x + 2) ^ 2) x :=
    hasDerivAt_highTailRationalL hx.le
  have hprod := (hsqrt.mul hexp).mul hL
  convert hprod using 1
  dsimp only [Pi.mul_apply]
  unfold highTailRationalL
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hden_ne : x ^ 2 + 4 * x + 2 ≠ 0 := by positivity
  field_simp [hsqrt_ne, hden_ne]
  rw [hsq]
  ring

/-- Strict decrease of `x ↦ √x * exp(-x) * highTailRationalL x` on `[1 / 4, ∞)` via `C20`
(`sections/fourier.tex`, lines 2208–2209). -/
theorem strictAntiOn_sqrt_mul_exp_mul_highTailRationalL :
    StrictAntiOn (fun x : ℝ => Real.sqrt x * Real.exp (-x) * highTailRationalL x)
      (Set.Ici (1 / 4 : ℝ)) := by
  let f : ℝ → ℝ := fun x => Real.sqrt x * Real.exp (-x) * highTailRationalL x
  have hcont : ContinuousOn f (Set.Ici (1 / 4 : ℝ)) := by
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact Real.continuous_sqrt.continuousOn
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
    · unfold highTailRationalL
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
      have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
      positivity
  refine strictAntiOn_of_deriv_neg (convex_Ici (1 / 4 : ℝ)) hcont fun x hx => ?_
  rw [interior_Ici] at hx
  have hx_ge : (1 / 4 : ℝ) ≤ x := hx.le
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_ge
  change deriv f x < 0
  rw [(hasDerivAt_sqrt_mul_exp_mul_highTailRationalL hx_pos).deriv]
  have hnum_pos : 0 < (2 * x ^ 4 + 13 * x ^ 3 + 22 * x ^ 2 + 10 * x - 4) * Real.exp (-x) :=
    mul_pos (certAtlasA12HighZeroPiece hx_ge) (Real.exp_pos _)
  have hden_pos : 0 < 2 * Real.sqrt x * (x ^ 2 + 4 * x + 2) ^ 2 := by positivity
  have hneg :
      -(2 * x ^ 4 + 13 * x ^ 3 + 22 * x ^ 2 + 10 * x - 4) * Real.exp (-x) /
          (2 * Real.sqrt x * (x ^ 2 + 4 * x + 2) ^ 2) =
        -((2 * x ^ 4 + 13 * x ^ 3 + 22 * x ^ 2 + 10 * x - 4) * Real.exp (-x) /
          (2 * Real.sqrt x * (x ^ 2 + 4 * x + 2) ^ 2)) := by ring
  rw [hneg]
  exact neg_lt_zero.mpr (div_pos hnum_pos hden_pos)

/-- Antitonicity of `x ↦ √x * exp(-x) * highTailRationalL x` on `[1 / 4, ∞)` via `C20`. -/
theorem antitoneOn_sqrt_mul_exp_mul_highTailRationalL :
    AntitoneOn (fun x : ℝ => Real.sqrt x * Real.exp (-x) * highTailRationalL x)
      (Set.Ici (1 / 4 : ℝ)) :=
  strictAntiOn_sqrt_mul_exp_mul_highTailRationalL.antitoneOn

end BerryEsseen
