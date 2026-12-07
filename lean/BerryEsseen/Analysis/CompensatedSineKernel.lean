module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compensated Sine Kernel (`j:fourier:inversion`)

This module establishes the scalar sign, domination, integrability, and exact evaluation
properties of the compensated sine kernel `(t * y - sin(t * y)) / t^3` on `(0, ∞)` used in
the atom-safe compensated Fourier inversion formula (`sections/fourier.tex`, Lemma `j:fourier:inversion`,
lines 1734–1752):

1. **Positivity and cubic Taylor bound for `v - sin v` (`0 ≤ v`):**
   - `0 ≤ v - sin v` (`sub_sin_nonneg`) and `0 < v - sin v` for `0 < v` (`sub_sin_pos`).
   - `1 - cos v ≤ v^2 / 2` and `v - sin v ≤ v^3 / 6`.

2. **Sign, modulus, endpoint domination, and integrability on `(0, ∞)`:**
   - `(t * y - sin(t * y)) / t^3` has the sign of `y` for `0 < t`, with
     `|(t * y - sin(t * y)) / t^3| = (t * |y| - sin(t * |y|)) / t^3`.
   - Near-zero domination `≤ |y|^3 / 6` and large-`t` domination `≤ (t * |y| + 1) / t^3`.
   - `IntegrableOn (fun t : ℝ => (t * y - Real.sin (t * y)) / t ^ 3) (Set.Ioi 0)`.

3. **Exact improper cosine and compensated-sine integrals:**
   - `∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2 = Real.pi / 2`
     (proved via Tonelli/Fubini on `(0, ∞)^2` against the nonnegative Laplace kernel
     `s * (1 - cos t) * exp(-s * t)` and `∫_{(0, ∞)} (1 + s^2)⁻¹ ds = π / 2`).
   - `∫ t in Set.Ioi (0 : ℝ), (t * y - Real.sin (t * y)) / t ^ 3 = (Real.pi / 4) * (y * |y|)`.
   - `∫ t in Set.Ioi (0 : ℝ), |(t * y - Real.sin (t * y)) / t ^ 3| = (Real.pi / 4) * y ^ 2`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace BerryEsseen

/-! ## 1. Elementary calculus inequalities for `v - sin v` and `1 - cos v` -/

/-- Nonnegativity `0 ≤ v - sin v` for `0 ≤ v`. -/
theorem sub_sin_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ v - Real.sin v := by
  have hmono : Monotone fun u : ℝ => u - Real.sin u := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun u => ?_
    have hd : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos u) u :=
      (hasDerivAt_id' u).sub (Real.hasDerivAt_sin u)
    rw [hd.deriv]
    linarith [Real.cos_le_one u]
  simpa using hmono hv

/-- Strict positivity `0 < v - sin v` for `0 < v`. -/
theorem sub_sin_pos {v : ℝ} (hv : 0 < v) : 0 < v - Real.sin v := by
  by_cases hv1 : 1 < v
  · linarith [Real.sin_le_one v]
  · have hv1' : v ≤ 1 := not_lt.mp hv1
    obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u - Real.sin u)
      (fun u => (1 : ℝ) - Real.cos u) (by linarith : v / 2 < v)
      (by fun_prop) (fun u _ => (hasDerivAt_id' u).sub (Real.hasDerivAt_sin u))
    have hc_in : c ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨by linarith [hc.1], by linarith [hc.2, Real.two_le_pi]⟩
    have hsin_c : 0 < Real.sin c := Real.sin_pos_of_mem_Ioo hc_in
    have hcos_c : Real.cos c < 1 := by
      have hsq : Real.cos c ^ 2 < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq c, sq_pos_of_pos hsin_c]
      rcases (Real.cos_le_one c).eq_or_lt with heq | hlt
      · exfalso; rw [heq] at hsq; norm_num at hsq
      · exact hlt
    have hhalf_nonneg : 0 ≤ v / 2 - Real.sin (v / 2) := sub_sin_nonneg (by linarith)
    have hpos_diff : 0 < (v - Real.sin v) - (v / 2 - Real.sin (v / 2)) := by
      have hv2 : 0 < v - v / 2 := by linarith
      rw [eq_div_iff hv2.ne'] at hderiv
      nlinarith
    linarith

/-- Quadratic upper bound `1 - cos v ≤ v^2 / 2` for all `v : ℝ`. -/
theorem one_sub_cos_le_sq_div_two (v : ℝ) : 1 - Real.cos v ≤ v ^ 2 / 2 := by
  suffices h : ∀ u : ℝ, 0 ≤ u → 1 - Real.cos u ≤ u ^ 2 / 2 by
    rcases le_total 0 v with hv | hv
    · exact h v hv
    · simpa [Real.cos_neg, neg_sq] using h (-v) (neg_nonneg.mpr hv)
  intro u hu
  have hmono : MonotoneOn (fun x : ℝ => x ^ 2 / 2 - (1 - Real.cos x)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro x hx
    have hd : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - (1 - Real.cos y))
        (x - Real.sin x) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        convert ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ) using 1
        ring
      have h2 : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1
        ring
      exact h1.sub h2
    rw [hd.deriv]
    exact sub_sin_nonneg (interior_Ici (a := (0 : ℝ)) ▸ hx |>.le)
  have h0 := hmono self_mem_Ici hu hu
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.cos_zero, sub_self] at h0
  linarith

/-- Cubic upper bound `v - sin v ≤ v^3 / 6` for `0 ≤ v`. -/
theorem sub_sin_le_cube_div_six {v : ℝ} (hv : 0 ≤ v) : v - Real.sin v ≤ v ^ 3 / 6 := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ 3 / 6 - (x - Real.sin x)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro x _
    have hd : HasDerivAt (fun y : ℝ => y ^ 3 / 6 - (y - Real.sin y))
        (x ^ 2 / 2 - (1 - Real.cos x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
        convert ((hasDerivAt_id' x).pow 3).div_const (6 : ℝ) using 1
        ring
      exact h1.sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
    rw [hd.deriv]
    linarith [one_sub_cos_le_sq_div_two x]
  have h0 := hmono self_mem_Ici hv hv
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.sin_zero, sub_self] at h0
  linarith

/-! ## 2. Sign, modulus, domination, and integrability of `(t * y - sin(t * y)) / t^3` -/

/-- Scalar compensated sine kernel `K(y, t) = (t * y - sin(t * y)) / t^3`. -/
def compensatedSineKernel (y t : ℝ) : ℝ :=
  (t * y - Real.sin (t * y)) / t ^ 3

/-- Nonnegativity of `(t * y - sin(t * y)) / t^3` when `0 ≤ y` and `0 < t`. -/
theorem compensatedSineKernel_nonneg {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    0 ≤ (t * y - Real.sin (t * y)) / t ^ 3 :=
  div_nonneg (sub_sin_nonneg (mul_nonneg ht.le hy)) (pow_nonneg ht.le 3)

/-- Nonpositivity of `(t * y - sin(t * y)) / t^3` when `y ≤ 0` and `0 < t`. -/
theorem compensatedSineKernel_nonpos {y t : ℝ} (hy : y ≤ 0) (ht : 0 < t) :
    (t * y - Real.sin (t * y)) / t ^ 3 ≤ 0 := by
  have hneg : t * y - Real.sin (t * y) = -(t * (-y) - Real.sin (t * (-y))) := by
    simp only [mul_neg, Real.sin_neg]
    ring
  rw [hneg, neg_div]
  exact neg_nonpos.mpr (compensatedSineKernel_nonneg (neg_nonneg.mpr hy) ht)

/-- Strict positivity of `(t * y - sin(t * y)) / t^3` when `0 < y` and `0 < t`. -/
theorem compensatedSineKernel_pos {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    0 < (t * y - Real.sin (t * y)) / t ^ 3 :=
  div_pos (sub_sin_pos (mul_pos ht hy)) (pow_pos ht 3)

/-- Strict negativity of `(t * y - sin(t * y)) / t^3` when `y < 0` and `0 < t`. -/
theorem compensatedSineKernel_neg {y t : ℝ} (hy : y < 0) (ht : 0 < t) :
    (t * y - Real.sin (t * y)) / t ^ 3 < 0 := by
  have hneg : t * y - Real.sin (t * y) = -(t * (-y) - Real.sin (t * (-y))) := by
    simp only [mul_neg, Real.sin_neg]
    ring
  rw [hneg, neg_div]
  exact neg_lt_zero.mpr (compensatedSineKernel_pos (neg_pos.mpr hy) ht)

/-- Consistent sign `0 ≤ y * ((t * y - sin(t * y)) / t^3)` for every `y : ℝ` and `0 < t`. -/
theorem mul_compensatedSineKernel_nonneg (y : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ y * ((t * y - Real.sin (t * y)) / t ^ 3) := by
  rcases le_total 0 y with hy | hy
  · exact mul_nonneg hy (compensatedSineKernel_nonneg hy ht)
  · exact mul_nonneg_of_nonpos_of_nonpos hy (compensatedSineKernel_nonpos hy ht)

/-- Exact modulus identity `|(t * y - sin(t * y)) / t^3| = (t * |y| - sin(t * |y|)) / t^3`
for `0 < t`. -/
theorem abs_compensatedSineKernel {y t : ℝ} (ht : 0 < t) :
    |(t * y - Real.sin (t * y)) / t ^ 3| = (t * |y| - Real.sin (t * |y|)) / t ^ 3 := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (compensatedSineKernel_nonneg hy ht)]
  · rw [abs_of_nonpos hy, abs_of_nonpos (compensatedSineKernel_nonpos hy ht)]
    simp only [mul_neg, Real.sin_neg]
    ring

/-- Near-zero domination `|(t * y - sin(t * y)) / t^3| ≤ |y|^3 / 6` for all `0 < t`. -/
theorem abs_compensatedSineKernel_le_cube_div_six (y : ℝ) {t : ℝ} (ht : 0 < t) :
    |(t * y - Real.sin (t * y)) / t ^ 3| ≤ |y| ^ 3 / 6 := by
  rw [abs_compensatedSineKernel ht, div_le_iff₀ (pow_pos ht 3)]
  have h := sub_sin_le_cube_div_six (mul_nonneg ht.le (abs_nonneg y))
  calc
    t * |y| - Real.sin (t * |y|) ≤ (t * |y|) ^ 3 / 6 := h
    _ = |y| ^ 3 / 6 * t ^ 3 := by ring

/-- Tail domination `|(t * y - sin(t * y)) / t^3| ≤ (t * |y| + 1) / t^3` for all `0 < t`. -/
theorem abs_compensatedSineKernel_le_tail (y : ℝ) {t : ℝ} (ht : 0 < t) :
    |(t * y - Real.sin (t * y)) / t ^ 3| ≤ (t * |y| + 1) / t ^ 3 := by
  rw [abs_compensatedSineKernel ht]
  gcongr
  linarith [Real.neg_one_le_sin (t * |y|)]

/-- Lebesgue integrability of `t ↦ (t * y - sin(t * y)) / t^3` on `(0, ∞)` for every `y : ℝ`. -/
theorem integrableOn_compensatedSineKernel (y : ℝ) :
    IntegrableOn (fun t : ℝ => (t * y - Real.sin (t * y)) / t ^ 3) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => (t * y - Real.sin (t * y)) / t ^ 3) (Ioi 0) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro t ht
    exact pow_ne_zero 3 (mem_Ioi.mp ht).ne'
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion, integrableOn_union]
  constructor
  · have hconst : IntegrableOn (fun _ : ℝ => |y| ^ 3 / 6) (Ioc (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' (hcont.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact abs_compensatedSineKernel_le_cube_div_six y ht.1
  · have hdom : IntegrableOn (fun t : ℝ => |y| * t ^ (-2 : ℝ) + t ^ (-3 : ℝ)) (Ioi 1) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul |y|).add
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one)
    refine hdom.mono'
      (hcont.mono (Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs]
    refine (abs_compensatedSineKernel_le_tail y ht0).trans ?_
    have hr2 : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast,
        one_div]
    have hr3 : t ^ (-3 : ℝ) = 1 / t ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast,
        one_div]
    rw [hr2, hr3]
    have h_eq : (t * |y| + 1) / t ^ 3 = |y| * (1 / t ^ 2) + 1 / t ^ 3 := by
      field_simp [ht0.ne']
    linarith

/-! ## 3. Exact improper Dirichlet/cosine integral `∫_{(0, ∞)} (1 - cos t) / t^2 dt = π / 2` -/

private def laplaceCosKernel (p : ℝ × ℝ) : ℝ :=
  p.1 * (1 - Real.cos p.2) * Real.exp (-p.1 * p.2)

private def laplaceCosAntiderivT (s t : ℝ) : ℝ :=
  (-1 + s * (s * Real.cos t - Real.sin t) / (1 + s ^ 2)) * Real.exp (-s * t)

private theorem hasDerivAt_laplaceCosAntiderivT (s t : ℝ) :
    HasDerivAt (laplaceCosAntiderivT s) (s * (1 - Real.cos t) * Real.exp (-s * t)) t := by
  unfold laplaceCosAntiderivT
  have hden : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
  have htrig : HasDerivAt (fun x : ℝ => -1 + s * (s * Real.cos x - Real.sin x) / (1 + s ^ 2))
      (s * (-s * Real.sin t - Real.cos t) / (1 + s ^ 2)) t := by
    have h1 : HasDerivAt (fun x : ℝ => s * Real.cos x - Real.sin x)
        (-s * Real.sin t - Real.cos t) t := by
      convert ((Real.hasDerivAt_cos t).const_mul s).sub (Real.hasDerivAt_sin t) using 1
      ring
    simpa using ((h1.const_mul s).div_const (1 + s ^ 2)).const_add (-1)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-s * x)) (-s * Real.exp (-s * t)) t := by
    have hlin : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by
      simpa using (hasDerivAt_id' t).const_mul (-s)
    convert hlin.exp using 1
    ring
  convert htrig.mul hexp using 1
  field_simp [hden]
  ring

private theorem tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => a * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have h2 : Tendsto (fun x : ℝ => -(a * x)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp h1
  have h3 : (fun x : ℝ => Real.exp (-a * x)) = fun x : ℝ => Real.exp (-(a * x)) := by
    funext x; ring_nf
  rw [h3]
  exact Real.tendsto_exp_atBot.comp h2

private theorem integrableOn_laplaceCos_t {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => s * (1 - Real.cos t) * Real.exp (-s * t)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul (2 * s)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg hs.le (by linarith [Real.cos_le_one t])) (Real.exp_pos _).le)]
  calc
    s * (1 - Real.cos t) * Real.exp (-s * t)
        ≤ s * 2 * Real.exp (-s * t) := by
          gcongr
          linarith [Real.neg_one_le_cos t]
    _ = 2 * s * Real.exp (-s * t) := by ring

private theorem integral_Ioi_laplaceCos_t {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), s * (1 - Real.cos t) * Real.exp (-s * t) = (1 + s ^ 2)⁻¹ := by
  have hint := integrableOn_laplaceCos_t hs
  have htend : Tendsto (laplaceCosAntiderivT s) atTop (𝓝 0) := by
    let C : ℝ := 1 + s * (s + 1) / (1 + s ^ 2)
    have hzero : Tendsto (fun t : ℝ => C * Real.exp (-s * t)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hs).const_mul C
    refine squeeze_zero_norm (fun t => ?_) hzero
    unfold laplaceCosAntiderivT
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have habs_trig : |s * Real.cos t - Real.sin t| ≤ s + 1 := by
      calc
        |s * Real.cos t - Real.sin t| ≤ |s * Real.cos t| + |Real.sin t| := abs_sub _ _
        _ = s * |Real.cos t| + |Real.sin t| := by rw [abs_mul, abs_of_pos hs]
        _ ≤ s * 1 + 1 := by
          gcongr
          · exact Real.abs_cos_le_one t
          · exact Real.abs_sin_le_one t
        _ = s + 1 := by ring
    have hden_pos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    calc
      |-1 + s * (s * Real.cos t - Real.sin t) / (1 + s ^ 2)|
          ≤ |-1| + |s * (s * Real.cos t - Real.sin t) / (1 + s ^ 2)| := abs_add_le _ _
      _ = 1 + s * |s * Real.cos t - Real.sin t| / (1 + s ^ 2) := by
          rw [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hden_pos]
      _ ≤ 1 + s * (s + 1) / (1 + s ^ 2) := by gcongr
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hasDerivAt_laplaceCosAntiderivT s t) hint htend
  rw [hval]
  unfold laplaceCosAntiderivT
  have hden : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
  simp only [Real.cos_zero, Real.sin_zero, mul_zero, Real.exp_zero, mul_one, sub_zero]
  field_simp [hden]
  ring

private def laplaceCosAntiderivS (t s : ℝ) : ℝ :=
  -((1 - Real.cos t) * (s * t + 1) / t ^ 2) * Real.exp (-s * t)

private theorem hasDerivAt_laplaceCosAntiderivS {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    HasDerivAt (laplaceCosAntiderivS t) (s * (1 - Real.cos t) * Real.exp (-s * t)) s := by
  unfold laplaceCosAntiderivS
  have hlin : HasDerivAt (fun x : ℝ => -((1 - Real.cos t) * (x * t + 1) / t ^ 2))
      (-((1 - Real.cos t) * t / t ^ 2)) s := by
    have h1 : HasDerivAt (fun x : ℝ => x * t + 1) t s := by
      simpa using ((hasDerivAt_id' s).mul_const t).add_const (1 : ℝ)
    exact ((h1.const_mul (1 - Real.cos t)).div_const (t ^ 2)).neg
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x * t)) (-t * Real.exp (-s * t)) s := by
    have h2 : HasDerivAt (fun x : ℝ => -x * t) (-t) s := by
      convert ((hasDerivAt_id' s).neg.mul_const t) using 1
      ring
    convert h2.exp using 1
    ring
  convert hlin.mul hexp using 1
  field_simp [ht]
  ring

private theorem mul_exp_neg_le_inv {t s : ℝ} (ht : 0 < t) :
    s * Real.exp (-s * t) ≤ (2 / t) * Real.exp (-(t / 2) * s) := by
  have hexp_le : s * t / 2 ≤ Real.exp (s * t / 2) := by
    linarith [Real.add_one_le_exp (s * t / 2)]
  have hprod : Real.exp (s * t / 2) * Real.exp (-s * t) = Real.exp (-(t / 2) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-s * t)).le
  rw [hprod] at hmul
  have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ t / 2 by positivity)
  calc
    s * Real.exp (-s * t) = (s * t / 2 * Real.exp (-s * t)) / (t / 2) := by
      field_simp [ht.ne']
    _ ≤ Real.exp (-(t / 2) * s) / (t / 2) := hdiv
    _ = (2 / t) * Real.exp (-(t / 2) * s) := by field_simp [ht.ne']

private theorem integral_Ioi_laplaceCos_s {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), s * (1 - Real.cos t) * Real.exp (-s * t) =
      (1 - Real.cos t) / t ^ 2 := by
  have hc : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  have hint : IntegrableOn (fun s : ℝ => s * (1 - Real.cos t) * Real.exp (-s * t)) (Ioi 0) := by
    have hexp : IntegrableOn (fun s : ℝ => Real.exp (-(t / 2) * s)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith : -(t / 2) < 0) 0
    refine (hexp.const_mul ((1 - Real.cos t) * (2 / t))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs.le hc) (Real.exp_pos _).le)]
    have hb := mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv ht (s := s)) hc
    linarith
  have htend : Tendsto (laplaceCosAntiderivS t) atTop (𝓝 0) := by
    have hzero1 : Tendsto (fun s : ℝ => ((1 - Real.cos t) * 2 / t ^ 2) * Real.exp (-(t / 2) * s))
        atTop (𝓝 0) := by
      convert (tendsto_exp_neg_mul_atTop (half_pos ht)).const_mul
        ((1 - Real.cos t) * 2 / t ^ 2) using 1
      simp
    have hzero2 : Tendsto (fun s : ℝ => ((1 - Real.cos t) / t ^ 2) * Real.exp (-t * s))
        atTop (𝓝 0) := by
      convert (tendsto_exp_neg_mul_atTop ht).const_mul ((1 - Real.cos t) / t ^ 2) using 1
      simp
    have hzero : Tendsto (fun s : ℝ =>
        ((1 - Real.cos t) * 2 / t ^ 2) * Real.exp (-(t / 2) * s) +
          ((1 - Real.cos t) / t ^ 2) * Real.exp (-t * s)) atTop (𝓝 0) := by
      simpa only [add_zero] using hzero1.add hzero2
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
    unfold laplaceCosAntiderivS
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    have hnonneg : 0 ≤ ((1 - Real.cos t) * (s * t + 1) / t ^ 2) * Real.exp (-s * t) :=
      mul_nonneg (div_nonneg (mul_nonneg hc (by positivity)) (sq_nonneg t)) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_of_nonneg hnonneg]
    have hst : Real.exp (-s * t) = Real.exp (-t * s) := by congr 1; ring
    have hb := mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv ht (s := s)) (div_nonneg hc ht.le)
    calc
      ((1 - Real.cos t) * (s * t + 1) / t ^ 2) * Real.exp (-s * t)
          = ((1 - Real.cos t) / t) * (s * Real.exp (-s * t)) +
              ((1 - Real.cos t) / t ^ 2) * Real.exp (-t * s) := by
                rw [← hst]
                field_simp [ht.ne']
      _ ≤ ((1 - Real.cos t) / t) * ((2 / t) * Real.exp (-(t / 2) * s)) +
            ((1 - Real.cos t) / t ^ 2) * Real.exp (-t * s) := by linarith
      _ = ((1 - Real.cos t) * 2 / t ^ 2) * Real.exp (-(t / 2) * s) +
            ((1 - Real.cos t) / t ^ 2) * Real.exp (-t * s) := by
              congr 1
              field_simp [ht.ne']
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hasDerivAt_laplaceCosAntiderivS ht.ne' s) hint htend
  rw [hval]
  unfold laplaceCosAntiderivS
  simp

private theorem integrable_laplaceCosKernel :
    Integrable laplaceCosKernel
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff (Continuous.aestronglyMeasurable (by unfold laplaceCosKernel; fun_prop))]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact integrableOn_laplaceCos_t hs
  · refine integrable_inv_one_add_sq.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hnorm : ∫ t in Ioi (0 : ℝ), ‖laplaceCosKernel (s, t)‖ =
        ∫ t in Ioi (0 : ℝ), s * (1 - Real.cos t) * Real.exp (-s * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      unfold laplaceCosKernel
      exact Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg hs.le (by linarith [Real.cos_le_one t])) (Real.exp_pos _).le)
    exact (hnorm.trans (integral_Ioi_laplaceCos_t hs)).symm

/-- Lebesgue integrability of `(1 - cos t) / t^2` on `(0, ∞)`. -/
theorem integrableOn_one_sub_cos_div_sq :
    IntegrableOn (fun t : ℝ => (1 - Real.cos t) / t ^ 2) (Ioi 0) := by
  have hint_t := integrable_laplaceCosKernel.integral_prod_right
  refine hint_t.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact integral_Ioi_laplaceCos_s ht

/-- Exact improper cosine integral `∫_{(0, ∞)} (1 - cos t) / t^2 dt = π / 2`. -/
theorem integral_Ioi_one_sub_cos_div_sq :
    ∫ t in Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2 = Real.pi / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hprod : Integrable laplaceCosKernel (μ.prod μ) := integrable_laplaceCosKernel
  calc
    ∫ t in Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2
        = ∫ t, (∫ s, laplaceCosKernel (s, t) ∂μ) ∂μ := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            exact (integral_Ioi_laplaceCos_s ht).symm
    _ = ∫ z, laplaceCosKernel z ∂(μ.prod μ) := (integral_prod_symm _ hprod).symm
    _ = ∫ s, (∫ t, laplaceCosKernel (s, t) ∂μ) ∂μ := integral_prod _ hprod
    _ = ∫ s in Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          exact integral_Ioi_laplaceCos_t hs
    _ = Real.pi / 2 := by
          rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

/-! ## 4. Exact compensated sine integral `∫_{(0, ∞)} (t * y - sin(t * y)) / t^3 dt = (π / 4) y |y|` -/

private def unitKernelBoundary (t : ℝ) : ℝ :=
  if t = 0 then 0 else -(t - Real.sin t) / (2 * t ^ 2)

/-- Unit-scale evaluation `∫_{(0, ∞)} (t - sin t) / t^3 dt = π / 4`. -/
theorem integral_Ioi_sub_sin_div_cube :
    ∫ t in Ioi (0 : ℝ), (t - Real.sin t) / t ^ 3 = Real.pi / 4 := by
  have hcont : ContinuousWithinAt unitKernelBoundary (Ici 0) 0 := by
    rw [ContinuousWithinAt, show unitKernelBoundary 0 = 0 by simp [unitKernelBoundary],
      Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨6 * ε, by positivity, fun t ht hdist => ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist ⊢
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · simp [unitKernelBoundary, hε]
    · simp only [unitKernelBoundary, ht_pos.ne', ↓reduceIte]
      have hnn : 0 ≤ (t - Real.sin t) / (2 * t ^ 2) :=
        div_nonneg (sub_sin_nonneg ht_pos.le) (by positivity)
      rw [neg_div, abs_neg, abs_of_nonneg hnn]
      rw [abs_of_pos ht_pos] at hdist
      have hle : (t - Real.sin t) / (2 * t ^ 2) ≤ t / 12 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * t ^ 2)]
        have hc := sub_sin_le_cube_div_six ht_pos.le
        nlinarith
      linarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt unitKernelBoundary
        ((t - Real.sin t) / t ^ 3 - (1 - Real.cos t) / (2 * t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hfun : HasDerivAt (fun x : ℝ => -(x - Real.sin x) / (2 * x ^ 2))
        ((t - Real.sin t) / t ^ 3 - (1 - Real.cos t) / (2 * t ^ 2)) t := by
      have hnum : HasDerivAt (fun x : ℝ => -(x - Real.sin x)) (-(1 - Real.cos t)) t :=
        ((hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)).neg
      have hden : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
        convert ((hasDerivAt_id' t).pow 2).const_mul (2 : ℝ) using 1
        ring
      convert hnum.div hden (by positivity) using 1
      field_simp [ht0]
      ring
    refine hfun.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    simp [unitKernelBoundary, (mem_Ioi.mp hx).ne']
  have hint1 : IntegrableOn (fun t : ℝ => (t - Real.sin t) / t ^ 3) (Ioi 0) := by
    simpa using integrableOn_compensatedSineKernel 1
  have hint2 : IntegrableOn (fun t : ℝ => (1 - Real.cos t) / (2 * t ^ 2)) (Ioi 0) := by
    have hrew : (fun t : ℝ => (1 - Real.cos t) / (2 * t ^ 2)) =
        fun t : ℝ => (1 / 2 : ℝ) * ((1 - Real.cos t) / t ^ 2) := by
      funext t; ring
    rw [hrew]
    exact integrableOn_one_sub_cos_div_sq.const_mul (1 / 2)
  have htend : Tendsto unitKernelBoundary atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
    have ht1 : 1 ≤ t := mem_Ici.mp ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    simp only [unitKernelBoundary, ht0.ne', ↓reduceIte, Real.norm_eq_abs]
    have hnn : 0 ≤ (t - Real.sin t) / (2 * t ^ 2) :=
      div_nonneg (sub_sin_nonneg ht0.le) (by positivity)
    rw [neg_div, abs_neg, abs_of_nonneg hnn, inv_eq_one_div,
      div_le_div_iff₀ (by positivity : 0 < 2 * t ^ 2) ht0]
    have hsin : t - Real.sin t ≤ 2 * t := by linarith [Real.neg_one_le_sin t]
    nlinarith
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.sub hint2) htend
  simp only [unitKernelBoundary, ↓reduceIte, sub_zero] at hftc
  rw [integral_sub hint1 hint2] at hftc
  have hcos : ∫ t in Ioi (0 : ℝ), (1 - Real.cos t) / (2 * t ^ 2) = Real.pi / 4 := by
    have hrew : (fun t : ℝ => (1 - Real.cos t) / (2 * t ^ 2)) =
        fun t : ℝ => (1 / 2 : ℝ) * ((1 - Real.cos t) / t ^ 2) := by
      funext t; ring
    rw [hrew, integral_const_mul, integral_Ioi_one_sub_cos_div_sq]
    ring
  linarith

private theorem integral_Ioi_compensatedSineKernel_pos {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), (t * y - Real.sin (t * y)) / t ^ 3 = (Real.pi / 4) * y ^ 2 := by
  have hscale : ∀ t ∈ Ioi (0 : ℝ),
      (t * y - Real.sin (t * y)) / t ^ 3 =
        y ^ 3 * (((t * y) - Real.sin (t * y)) / (t * y) ^ 3) := by
    intro t ht
    field_simp [ht.ne', hy.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul,
    integral_comp_mul_right_Ioi (fun u : ℝ => (u - Real.sin u) / u ^ 3) 0 hy]
  simp only [zero_mul, smul_eq_mul, integral_Ioi_sub_sin_div_cube]
  field_simp [hy.ne']

/-- Exact compensated sine integral (`sections/fourier.tex`, eq. 1746):
`∫_{(0, ∞)} (t * y - sin(t * y)) / t^3 dt = (π / 4) * (y * |y|)` for every `y : ℝ`. -/
theorem integral_Ioi_compensatedSineKernel (y : ℝ) :
    ∫ t in Ioi (0 : ℝ), (t * y - Real.sin (t * y)) / t ^ 3 = (Real.pi / 4) * (y * |y|) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hpos : 0 < -y := neg_pos.mpr hy
    have hrew : (fun t : ℝ => (t * y - Real.sin (t * y)) / t ^ 3) =
        fun t : ℝ => -((t * (-y) - Real.sin (t * (-y))) / t ^ 3) := by
      funext t
      simp only [mul_neg, Real.sin_neg]
      ring
    rw [hrew, integral_neg, integral_Ioi_compensatedSineKernel_pos hpos, abs_of_neg hy]
    ring
  · simp
  · rw [integral_Ioi_compensatedSineKernel_pos hy, abs_of_pos hy, sq]

/-- Exact absolute compensated sine integral:
`∫_{(0, ∞)} |(t * y - sin(t * y)) / t^3| dt = (π / 4) * y^2` for every `y : ℝ`. -/
theorem integral_Ioi_abs_compensatedSineKernel (y : ℝ) :
    ∫ t in Ioi (0 : ℝ), |(t * y - Real.sin (t * y)) / t ^ 3| = (Real.pi / 4) * y ^ 2 := by
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      |(t * y - Real.sin (t * y)) / t ^ 3| = (t * |y| - Real.sin (t * |y|)) / t ^ 3 :=
    fun _ ht => abs_compensatedSineKernel ht
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_compensatedSineKernel |y|,
    abs_abs, ← sq, sq_abs]

end BerryEsseen
