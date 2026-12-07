module

public import BerryEsseen.Analysis.CharacteristicTaylor
public import BerryEsseen.Probability.FourSummandLocalization

/-!
# Four-Summand Defect Measure, Hermite–Genocchi Enclosures, and Five-Price Resource Pricing

Formalizes the characteristic-function defect representation (`j:finite:n4measure`),
Hermite–Genocchi smoothness/series enclosures, defect resource identities, and five-price
linear/modulus pricing (`j:finite:n4priced`) of Section `j:finite:n4physical`
(`main.tex`, lines 2399–2592):

1. **Reference characteristic function (`marginalCharFun_n4ReferenceLaw`):**
   Explicit three-atom formula for `g(q) = marginalCharFun (n4ReferenceLaw P hP) q`.
2. **Smooth Hermite–Genocchi divided-difference kernel (`n4HermiteGenocchi`, `n4HermiteKernel`):**
   Defined without singular quotients as the iterated `[0, 1]` integral for
   `r_q(σ, y) = exp(i σ q ·)[0, c_σ, c_σ, y]`, proving:
   - Exact Hermite interpolation remainder `exp(i θ y) - H(θ, c, y) = y (y - c)^2 r(θ, c, y)`;
   - Uniform cubic bound `‖r_q(σ, y)‖ ≤ |q|^3 / 6` and quadratic bound `|y| ‖r_q(σ, y)‖ ≤ q^2`;
   - Spatial and contact Lipschitz bounds `‖∂_y r_q‖ ≤ q^4 / 24` and `‖∂_c r_q‖ ≤ q^4 / 12`
     (`main.tex`, lines 2453–2455);
   - Exact Hermite–Genocchi polynomial recurrence `b_m, h_m` and truncation bound
     `(|q|^3 / 6) (|q| R_*)^{M+1} / (M + 1)!` (`main.tex`, lines 2451–2458).
3. **Characteristic-function defect identity (`j:finite:n4measure`, `main.tex`, line 2408):**
   Division-free identity valid simultaneously for `η = 0` and `η > 0` without atomlessness:
   `marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q = ∫ x, W(x) r_q(x) ∂P`,
   giving `‖φ_P(q) - g(q)‖ ≤ η |q|^3 / 6` and `φ_P = g` when `η = 0`.
4. **Resource identities (`main.tex`, lines 2415–2419) and `$k_0$` quadratic radius (line 2570):**
   Exact `P`-integrals for `W k_0`, `W k_2`, and `W k_1` on positive/negative sign classes,
   retaining atoms `{0}`, `{-a}`, `{b}`, and proving the unrestricted quadratic bound
   `‖φ_P(q) - g(q)‖ ≤ max(a, b)^2 (1 - w) q^2`.
5. **Five-price resource pricing (`j:finite:n4priced`, `main.tex`, lines 2443, 2580):**
   Proves both the signed multi-frequency linear response bound
   `Re ∑_{j ∈ L} 4 κ_j g(q_j)^3 (φ_P(q_j) - g(q_j)) ≤ p_0 λ_0 + u (λ_+ + λ_-) + S_H η`
   and the single-frequency modulus affine radius bound
   `‖φ_P(q) - g(q)‖ ≤ p_0 λ_0 + u (λ_+ + λ_-) + S_j η`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BerryEsseen

/-! ## 1. Reference Law Characteristic Function -/

private theorem integral_n4ReferenceMeasure_complex {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (f : ℝ → ℂ) :
    (∫ x : ℝ, f x ∂n4ReferenceMeasure P) =
      ((halfAbsMean P / n4RefA P : ℝ) : ℂ) * f (-n4RefA P) +
        ((1 - n4RefW P : ℝ) : ℂ) * f 0 +
        ((halfAbsMean P / n4RefB P : ℝ) : ℂ) * f (n4RefB P) := by
  have hw1 : 0 ≤ halfAbsMean P / n4RefA P :=
    div_nonneg hP.halfAbsMean_pos.le hP.n4RefA_pos.le
  have hw2 : 0 ≤ 1 - n4RefW P := sub_nonneg.mpr hP.n4RefW_mem_Ioc.2
  have hw3 : 0 ≤ halfAbsMean P / n4RefB P :=
    div_nonneg hP.halfAbsMean_pos.le hP.n4RefB_pos.le
  have hi1 : Integrable f (ENNReal.ofReal (halfAbsMean P / n4RefA P) • Measure.dirac (-n4RefA P)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hi2 : Integrable f (ENNReal.ofReal (1 - n4RefW P) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hi3 : Integrable f (ENNReal.ofReal (halfAbsMean P / n4RefB P) • Measure.dirac (n4RefB P)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  unfold n4ReferenceMeasure
  rw [integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw2, ENNReal.toReal_ofReal hw3,
    Complex.real_smul]

/-- Explicit characteristic function `g(q)` of the three-point standardized reference law `Q`
(`j:finite:n4-reference`, `main.tex`, line 2321). -/
theorem marginalCharFun_n4ReferenceLaw {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (q : ℝ) :
    marginalCharFun (n4ReferenceLaw P hP) q =
      ((halfAbsMean P / n4RefA P : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (q : ℂ) * (n4RefA P : ℂ)) +
        ((1 - n4RefW P : ℝ) : ℂ) +
        ((halfAbsMean P / n4RefB P : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (n4RefB P : ℂ)) := by
  rw [marginalCharFun_apply]
  change (∫ x : ℝ, Complex.exp ((q : ℂ) * (x : ℂ) * Complex.I) ∂n4ReferenceMeasure P) = _
  rw [integral_n4ReferenceMeasure_complex hP]
  have h1 : (q : ℂ) * ((-n4RefA P : ℝ) : ℂ) * Complex.I =
      -Complex.I * (q : ℂ) * (n4RefA P : ℂ) := by push_cast; ring
  have h2 : (q : ℂ) * ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  have h3 : (q : ℂ) * (n4RefB P : ℂ) * Complex.I =
      Complex.I * (q : ℂ) * (n4RefB P : ℂ) := by ring
  rw [h1, h2, h3, Complex.exp_zero, mul_one]

/-! ## 2. Smooth Hermite–Genocchi Divided-Difference Kernel and Enclosures -/

/-- Smooth Hermite–Genocchi kernel `r(θ, c, y) = exp(i θ ·)[0, c, c, y]` defined for all
`θ, c, y : ℝ` without singular quotients:
`∫_{0}^1 (1 - s) s (∫_{0}^1 (i θ)^3 exp(i θ ((1 - s) c + s u y)) du) ds`
(`main.tex`, lines 2404–2408, 2450). -/
def n4HermiteGenocchi (θ c y : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (((1 - s) * s : ℝ) : ℂ) *
    (∫ u in (0 : ℝ)..1,
      (Complex.I * (θ : ℂ)) ^ 3 *
        Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)))

/-- Law-specialized Hermite–Genocchi kernel `r_q(sgn x, |x|)` (`main.tex`, line 2404). -/
def n4HermiteKernel (P : ProbabilityMeasure ℝ) (q x : ℝ) : ℂ :=
  n4HermiteGenocchi (realSign x * q) (n4ScaleC P x) |x|

private theorem norm_cexp_I_mul_real (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem norm_cexp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ))‖ ≤ |b - a| := by
  have hfac : Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ)) =
      Complex.exp (Complex.I * (a : ℂ)) * expImagTaylorRem 1 (b - a) := by
    unfold expImagTaylorRem
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_sub, mul_one,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, norm_cexp_I_mul_real, one_mul]
  have h := norm_expImagTaylorRem_le 1 (b - a)
  norm_num [Nat.factorial] at h
  exact h

private theorem beta_nat_integral (p q : ℕ) :
    (∫ s in (0 : ℝ)..1, s ^ p * (1 - s) ^ q) =
      (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) (s ^ p) s := by
      intro s
      convert (hasDerivAt_pow (p + 1) s).div_const ((p + 1 : ℕ) : ℝ) using 1
      simp only [Nat.add_sub_cancel]
      have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hp1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((show Continuous (fun s : ℝ => s ^ p) by fun_prop).intervalIntegrable 0 1)]
    have hp0 : (0 : ℝ) ^ (p + 1) = 0 := zero_pow (Nat.succ_ne_zero p)
    rw [hp0, one_pow, zero_div, sub_zero, Nat.factorial_succ, Nat.cast_mul]
    have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpf, hp1]
  | succ q ih =>
    have hd : ∀ s : ℝ, HasDerivAt
        (fun t : ℝ => t ^ (p + 1) * (1 - t) ^ (q + 1))
        (((p + 1 : ℕ) : ℝ) * (s ^ p * (1 - s) ^ (q + 1)) -
          ((q + 1 : ℕ) : ℝ) * (s ^ (p + 1) * (1 - s) ^ q)) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => t ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * s ^ p) s := by
        simpa using hasDerivAt_pow (p + 1) s
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
        (hasDerivAt_id s).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (q + 1))
          (-((q + 1 : ℕ) : ℝ) * (1 - s) ^ q) s := by
        convert hsub.pow (q + 1) using 1
        simp only [Nat.add_sub_cancel]
        ring
      convert h1.mul h2 using 1
      ring
    have hint1 : IntervalIntegrable (fun s : ℝ => s ^ p * (1 - s) ^ (q + 1)) volume 0 1 :=
      (show Continuous (fun s : ℝ => s ^ p * (1 - s) ^ (q + 1)) by fun_prop).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ => s ^ (p + 1) * (1 - s) ^ q) volume 0 1 :=
      (show Continuous (fun s : ℝ => s ^ (p + 1) * (1 - s) ^ q) by fun_prop).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((hint1.const_mul _).sub (hint2.const_mul _))
    rw [zero_pow (Nat.succ_ne_zero p), zero_mul, sub_self, zero_pow (Nat.succ_ne_zero q),
      mul_zero, sub_zero, intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih (p + 1)] at hftc
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrel : ((p + 1 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..1, s ^ p * (1 - s) ^ (q + 1)) =
        ((q + 1 : ℕ) : ℝ) * ((p + 1).factorial * q.factorial / ((p + 1 + q + 1).factorial : ℝ)) := by
      linarith
    have hidx : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
    rw [hidx] at hrel
    apply mul_left_cancel₀ hp1
    rw [hrel]
    simp only [Nat.factorial_succ, Nat.cast_mul]
    ring

private theorem continuous_hg_outer (θ c y : ℝ) :
    Continuous (fun s : ℝ => (((1 - s) * s : ℝ) : ℂ) *
      (∫ u in (0 : ℝ)..1,
        (Complex.I * (θ : ℂ)) ^ 3 *
          Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)))) := by
  refine Continuous.mul (by fun_prop) ?_
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  let L : ℝ := |θ| ^ 4 * (|c| + |y|) + 1
  have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun s hs => ?_⟩
  rw [Complex.dist_eq, ← intervalIntegral.integral_sub
    ((show Continuous _ by fun_prop).intervalIntegrable 0 1)
    ((show Continuous _ by fun_prop).intervalIntegrable 0 1)]
  have hle :
      ‖∫ u in (0 : ℝ)..1,
        ((Complex.I * (θ : ℂ)) ^ 3 *
            Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)) -
          (Complex.I * (θ : ℂ)) ^ 3 *
            Complex.exp (Complex.I * (θ : ℂ) * (((1 - s₀) * c + s₀ * u * y : ℝ) : ℂ)))‖ ≤
      |θ| ^ 4 * (|c| + |y|) * |s - s₀| := by
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ : ℝ => |θ| ^ 4 * (|c| + |y|) * |s - s₀|)
      (by norm_num : (0 : ℝ) ≤ 1) ?_ (continuous_const.intervalIntegrable 0 1)).trans ?_
    · refine Filter.Eventually.of_forall fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      rw [← mul_sub, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have he1 : Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ) =
          Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ) := by push_cast; ring
      have he2 : Complex.I * (θ : ℂ) * (((1 - s₀) * c + s₀ * u * y : ℝ) : ℂ) =
          Complex.I * ((θ * ((1 - s₀) * c + s₀ * u * y) : ℝ) : ℂ) := by push_cast; ring
      rw [he1, he2]
      have hdiff := norm_cexp_I_sub_le (θ * ((1 - s₀) * c + s₀ * u * y))
        (θ * ((1 - s) * c + s * u * y))
      have halg : θ * ((1 - s) * c + s * u * y) - θ * ((1 - s₀) * c + s₀ * u * y) =
          θ * (s - s₀) * (u * y - c) := by ring
      rw [halg, abs_mul, abs_mul] at hdiff
      have huyc : |u * y - c| ≤ |c| + |y| := by
        have htri := abs_sub (u * y) c
        rw [abs_mul, abs_of_nonneg hu0] at htri
        nlinarith [abs_nonneg y]
      have hdiff2 : |θ| * |s - s₀| * |u * y - c| ≤ |θ| * (|c| + |y|) * |s - s₀| := by
        have := mul_le_mul_of_nonneg_left huyc (mul_nonneg (abs_nonneg θ) (abs_nonneg (s - s₀)))
        linarith
      have hm := mul_le_mul_of_nonneg_left (hdiff.trans hdiff2) (pow_nonneg (abs_nonneg θ) 3)
      calc
        |θ| ^ 3 * ‖Complex.exp (Complex.I * ↑(θ * ((1 - s) * c + s * u * y))) -
            Complex.exp (Complex.I * ↑(θ * ((1 - s₀) * c + s₀ * u * y)))‖
          ≤ |θ| ^ 3 * (|θ| * (|c| + |y|) * |s - s₀|) := hm
        _ = |θ| ^ 4 * (|c| + |y|) * |s - s₀| := by ring
    · simp
  have hdist : |s - s₀| < ε / L := (Real.dist_eq s s₀ ▸ hs).trans_le (min_le_right _ _)
  calc
    ‖∫ u in (0 : ℝ)..1,
      ((Complex.I * (θ : ℂ)) ^ 3 *
          Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)) -
        (Complex.I * (θ : ℂ)) ^ 3 *
          Complex.exp (Complex.I * (θ : ℂ) * (((1 - s₀) * c + s₀ * u * y : ℝ) : ℂ)))‖
      ≤ |θ| ^ 4 * (|c| + |y|) * |s - s₀| := hle
    _ ≤ L * |s - s₀| := by dsimp [L]; nlinarith [abs_nonneg (s - s₀)]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Uniform cubic bound `‖n4HermiteGenocchi θ c y‖ ≤ |θ|^3 / 6` (`main.tex`, line 2408). -/
theorem norm_n4HermiteGenocchi_le (θ c y : ℝ) :
    ‖n4HermiteGenocchi θ c y‖ ≤ |θ| ^ 3 / 6 := by
  unfold n4HermiteGenocchi
  have hinner : ∀ s : ℝ,
      ‖∫ u in (0 : ℝ)..1,
          (Complex.I * (θ : ℂ)) ^ 3 *
            Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ))‖ ≤
        |θ| ^ 3 := by
    intro s
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ : ℝ => |θ| ^ 3) (by norm_num : (0 : ℝ) ≤ 1) ?_
      (continuous_const.intervalIntegrable 0 1)).trans (by simp)
    refine Filter.Eventually.of_forall fun u _ => ?_
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, show Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ) =
        Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_I_mul_real, mul_one]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s : ℝ => |θ| ^ 3 * (s ^ 1 * (1 - s) ^ 1)) (by norm_num : (0 : ℝ) ≤ 1) ?_
    ((show Continuous (fun s : ℝ => |θ| ^ 3 * (s ^ 1 * (1 - s) ^ 1)) by
      fun_prop).intervalIntegrable 0 1)).trans ?_
  · refine Filter.Eventually.of_forall fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have h1s : 0 ≤ (1 - s) * s := mul_nonneg (by linarith) hs0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1s]
    have hm := mul_le_mul_of_nonneg_left (hinner s) h1s
    linarith
  · rw [intervalIntegral.integral_const_mul, beta_nat_integral 1 1]
    have hfac : ((1 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ) / ((1 + 1 + 1).factorial : ℝ) =
        1 / 6 := by norm_num [Nat.factorial]
    rw [hfac]
    exact le_of_eq (by ring)

/-- Uniform cubic bound `‖n4HermiteKernel P q x‖ ≤ |q|^3 / 6` (`main.tex`, line 2408). -/
theorem norm_n4HermiteKernel_le (P : ProbabilityMeasure ℝ) (q x : ℝ) :
    ‖n4HermiteKernel P q x‖ ≤ |q| ^ 3 / 6 := by
  unfold n4HermiteKernel
  refine (norm_n4HermiteGenocchi_le _ _ _).trans ?_
  have hsign : |realSign x| ≤ 1 := by
    unfold realSign
    split_ifs <;> norm_num
  have hprod : |realSign x * q| ≤ |q| := by
    rw [abs_mul]
    nlinarith [abs_nonneg q]
  have hpow : |realSign x * q| ^ 3 ≤ |q| ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) hprod 3
  linarith

private theorem mul_n4HermiteGenocchi_eq (θ c y : ℝ) :
    (y : ℂ) * n4HermiteGenocchi θ c y =
      ∫ s in (0 : ℝ)..1, (((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
        (Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * y : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c : ℝ) : ℂ)))) := by
  unfold n4HermiteGenocchi
  have hcont_inner : ∀ s : ℝ, Continuous (fun u : ℝ =>
      (Complex.I * (θ : ℂ)) ^ 3 *
        Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ))) := by
    intro s; fun_prop
  have hinner_ftc : ∀ s : ℝ,
      (y : ℂ) * ((((1 - s) * s : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..1,
          (Complex.I * (θ : ℂ)) ^ 3 *
            Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)))) =
      ((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
        (Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * y : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c : ℝ) : ℂ))) := by
    intro s
    let F : ℝ → ℂ := fun u =>
      (Complex.I * (θ : ℂ)) ^ 2 *
        Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ))
    have hd : ∀ u : ℝ, HasDerivAt F
        (((s * y : ℝ) : ℂ) * ((Complex.I * (θ : ℂ)) ^ 3 *
          Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)))) u := by
      intro u
      have hofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
        simpa only [Complex.ofRealCLM_apply] using! Complex.ofRealCLM.hasDerivAt (x := u)
      have harg : HasDerivAt
          (fun t : ℝ => Complex.I * (θ : ℂ) * ((1 - s : ℂ) * (c : ℂ) + (s : ℂ) * (t : ℂ) * (y : ℂ)))
          (Complex.I * (θ : ℂ) * ((s : ℂ) * 1 * (y : ℂ))) u := by
        have h1 := ((hofReal.const_mul (s : ℂ)).mul_const (y : ℂ)).const_add ((1 - s : ℂ) * (c : ℂ))
        simpa using h1.const_mul (Complex.I * (θ : ℂ))
      have hexp : HasDerivAt
          (fun t : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * t * y : ℝ) : ℂ)))
          (Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)) *
            (Complex.I * (θ : ℂ) * ((s : ℂ) * 1 * (y : ℂ)))) u := by
        have hfun : (fun t : ℝ =>
            Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * t * y : ℝ) : ℂ))) =
            fun t : ℝ => Complex.exp
              (Complex.I * (θ : ℂ) * ((1 - s : ℂ) * (c : ℂ) + (s : ℂ) * (t : ℂ) * (y : ℂ))) := by
          funext t; push_cast; rfl
        rw [hfun]
        convert harg.cexp using 1
        push_cast; ring
      convert hexp.const_mul ((Complex.I * (θ : ℂ)) ^ 2) using 1
      push_cast; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (((hcont_inner s).const_mul ((s * y : ℝ) : ℂ)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hftc
    have hrew : (y : ℂ) * ((((1 - s) * s : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..1,
          (Complex.I * (θ : ℂ)) ^ 3 *
            Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)))) =
        ((1 - s : ℝ) : ℂ) * (((s * y : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)))) := by
      push_cast; ring
    rw [hrew, hftc]
    dsimp [F]
    have ha1 : (1 - s) * c + s * 1 * y = (1 - s) * c + s * y := by ring
    have ha0 : (1 - s) * c + s * 0 * y = (1 - s) * c := by ring
    rw [ha1, ha0]
    ring
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => hinner_ftc s

/-- Quadratic bound `|y| * ‖n4HermiteGenocchi θ c y‖ ≤ θ^2` (`main.tex`, line 2571:
`y r_q = f[c, c, y] - f[0, c, c]`, hence `|r_q| ≤ q^2 / y`). -/
theorem abs_mul_norm_n4HermiteGenocchi_le (θ c y : ℝ) :
    |y| * ‖n4HermiteGenocchi θ c y‖ ≤ θ ^ 2 := by
  have hnorm : |y| * ‖n4HermiteGenocchi θ c y‖ = ‖(y : ℂ) * n4HermiteGenocchi θ c y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, mul_n4HermiteGenocchi_eq]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s : ℝ => 2 * θ ^ 2 * (s ^ 0 * (1 - s) ^ 1)) (by norm_num : (0 : ℝ) ≤ 1) ?_
    ((show Continuous (fun s : ℝ => 2 * θ ^ 2 * (s ^ 0 * (1 - s) ^ 1)) by
      fun_prop).intervalIntegrable 0 1)).trans ?_
  · refine Filter.Eventually.of_forall fun s hs => ?_
    have hs1 : s ≤ 1 := hs.2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hdiff :
        ‖Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * y : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c : ℝ) : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : Complex.I * (θ : ℂ) * (((1 - s) * c + s * y : ℝ) : ℂ) =
          Complex.I * ((θ * ((1 - s) * c + s * y) : ℝ) : ℂ) := by push_cast; ring
      have h2 : Complex.I * (θ : ℂ) * (((1 - s) * c : ℝ) : ℂ) =
          Complex.I * ((θ * ((1 - s) * c) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, norm_cexp_I_mul_real, norm_cexp_I_mul_real]
      norm_num
    have hm := mul_le_mul_of_nonneg_left hdiff (mul_nonneg (by linarith : 0 ≤ 1 - s) (sq_nonneg θ))
    linarith
  · rw [intervalIntegral.integral_const_mul, beta_nat_integral 0 1]
    norm_num [Nat.factorial]
    linarith

/-- Law-specialized quadratic bound `|x| * ‖n4HermiteKernel P q x‖ ≤ q^2` (`main.tex`, line 2571). -/
theorem abs_mul_norm_n4HermiteKernel_le (P : ProbabilityMeasure ℝ) (q x : ℝ) :
    |x| * ‖n4HermiteKernel P q x‖ ≤ q ^ 2 := by
  unfold n4HermiteKernel
  have h := abs_mul_norm_n4HermiteGenocchi_le (realSign x * q) (n4ScaleC P x) |x|
  rw [abs_abs] at h
  refine h.trans ?_
  have hsign : realSign x ^ 2 ≤ 1 := by
    unfold realSign
    split_ifs <;> norm_num
  nlinarith [sq_nonneg q]

/-- Spatial Lipschitz bound `‖n4HermiteGenocchi θ c y₂ - n4HermiteGenocchi θ c y₁‖ ≤ θ^4 / 24 * |y₂ - y₁|`
(`main.tex`, line 2454: `|∂_y r_q| ≤ q^4 / 24`). -/
theorem norm_n4HermiteGenocchi_sub_y_le (θ c y₁ y₂ : ℝ) :
    ‖n4HermiteGenocchi θ c y₂ - n4HermiteGenocchi θ c y₁‖ ≤ θ ^ 4 / 24 * |y₂ - y₁| := by
  unfold n4HermiteGenocchi
  rw [← intervalIntegral.integral_sub
    ((continuous_hg_outer θ c y₂).intervalIntegrable 0 1)
    ((continuous_hg_outer θ c y₁).intervalIntegrable 0 1)]
  have hinner_diff : ∀ s : ℝ, 0 ≤ s →
      ‖(∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y₂ : ℝ) : ℂ))) -
          (∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y₁ : ℝ) : ℂ)))‖ ≤
        θ ^ 4 * s / 2 * |y₂ - y₁| := by
    intro s hs0
    rw [← intervalIntegral.integral_sub
      ((show Continuous _ by fun_prop).intervalIntegrable 0 1)
      ((show Continuous _ by fun_prop).intervalIntegrable 0 1)]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun u : ℝ => θ ^ 4 * s * |y₂ - y₁| * (u ^ 1 * (1 - u) ^ 0))
      (by norm_num : (0 : ℝ) ≤ 1) ?_
      ((show Continuous (fun u : ℝ => θ ^ 4 * s * |y₂ - y₁| * (u ^ 1 * (1 - u) ^ 0)) by
        fun_prop).intervalIntegrable 0 1)).trans ?_
    · refine Filter.Eventually.of_forall fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1.le
      rw [← mul_sub, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have he1 : Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y₂ : ℝ) : ℂ) =
          Complex.I * ((θ * ((1 - s) * c + s * u * y₂) : ℝ) : ℂ) := by push_cast; ring
      have he2 : Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y₁ : ℝ) : ℂ) =
          Complex.I * ((θ * ((1 - s) * c + s * u * y₁) : ℝ) : ℂ) := by push_cast; ring
      rw [he1, he2]
      have hdiff := norm_cexp_I_sub_le (θ * ((1 - s) * c + s * u * y₁))
        (θ * ((1 - s) * c + s * u * y₂))
      have halg : θ * ((1 - s) * c + s * u * y₂) - θ * ((1 - s) * c + s * u * y₁) =
          θ * s * u * (y₂ - y₁) := by ring
      rw [halg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hu0] at hdiff
      have hm := mul_le_mul_of_nonneg_left hdiff (pow_nonneg (abs_nonneg θ) 3)
      have hθ4 : |θ| ^ 3 * |θ| = θ ^ 4 := by
        calc |θ| ^ 3 * |θ| = (|θ| ^ 2) ^ 2 := by ring
          _ = θ ^ 4 := by rw [sq_abs]; ring
      calc
        |θ| ^ 3 * ‖Complex.exp (Complex.I * ↑(θ * ((1 - s) * c + s * u * y₂))) -
            Complex.exp (Complex.I * ↑(θ * ((1 - s) * c + s * u * y₁)))‖
          ≤ |θ| ^ 3 * (|θ| * s * u * |y₂ - y₁|) := hm
        _ = (|θ| ^ 3 * |θ|) * s * |y₂ - y₁| * (u ^ 1 * (1 - u) ^ 0) := by ring
        _ = θ ^ 4 * s * |y₂ - y₁| * (u ^ 1 * (1 - u) ^ 0) := by rw [hθ4]
    · rw [intervalIntegral.integral_const_mul, beta_nat_integral 1 0]
      norm_num [Nat.factorial]
      linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s : ℝ => θ ^ 4 / 2 * |y₂ - y₁| * (s ^ 2 * (1 - s) ^ 1))
    (by norm_num : (0 : ℝ) ≤ 1) ?_
    ((show Continuous (fun s : ℝ => θ ^ 4 / 2 * |y₂ - y₁| * (s ^ 2 * (1 - s) ^ 1)) by
      fun_prop).intervalIntegrable 0 1)).trans ?_
  · refine Filter.Eventually.of_forall fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have h1s : 0 ≤ (1 - s) * s := mul_nonneg (by linarith) hs0
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1s]
    have hm := mul_le_mul_of_nonneg_left (hinner_diff s hs0) h1s
    linarith
  · rw [intervalIntegral.integral_const_mul, beta_nat_integral 2 1]
    norm_num [Nat.factorial]
    linarith

/-- Contact-scale Lipschitz bound
`‖n4HermiteGenocchi θ c₂ y - n4HermiteGenocchi θ c₁ y‖ ≤ θ^4 / 12 * |c₂ - c₁|`
(`main.tex`, line 2455: `|∂_c r_q| ≤ q^4 / 12`). -/
theorem norm_n4HermiteGenocchi_sub_c_le (θ c₁ c₂ y : ℝ) :
    ‖n4HermiteGenocchi θ c₂ y - n4HermiteGenocchi θ c₁ y‖ ≤ θ ^ 4 / 12 * |c₂ - c₁| := by
  unfold n4HermiteGenocchi
  rw [← intervalIntegral.integral_sub
    ((continuous_hg_outer θ c₂ y).intervalIntegrable 0 1)
    ((continuous_hg_outer θ c₁ y).intervalIntegrable 0 1)]
  have hinner_diff : ∀ s : ℝ, s ≤ 1 →
      ‖(∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c₂ + s * u * y : ℝ) : ℂ))) -
          (∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c₁ + s * u * y : ℝ) : ℂ)))‖ ≤
        θ ^ 4 * (1 - s) * |c₂ - c₁| := by
    intro s hs1
    rw [← intervalIntegral.integral_sub
      ((show Continuous _ by fun_prop).intervalIntegrable 0 1)
      ((show Continuous _ by fun_prop).intervalIntegrable 0 1)]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ : ℝ => θ ^ 4 * (1 - s) * |c₂ - c₁|) (by norm_num : (0 : ℝ) ≤ 1) ?_
      (continuous_const.intervalIntegrable 0 1)).trans (by simp)
    refine Filter.Eventually.of_forall fun u _ => ?_
    rw [← mul_sub, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have he1 : Complex.I * (θ : ℂ) * (((1 - s) * c₂ + s * u * y : ℝ) : ℂ) =
        Complex.I * ((θ * ((1 - s) * c₂ + s * u * y) : ℝ) : ℂ) := by push_cast; ring
    have he2 : Complex.I * (θ : ℂ) * (((1 - s) * c₁ + s * u * y : ℝ) : ℂ) =
        Complex.I * ((θ * ((1 - s) * c₁ + s * u * y) : ℝ) : ℂ) := by push_cast; ring
    rw [he1, he2]
    have hdiff := norm_cexp_I_sub_le (θ * ((1 - s) * c₁ + s * u * y))
      (θ * ((1 - s) * c₂ + s * u * y))
    have halg : θ * ((1 - s) * c₂ + s * u * y) - θ * ((1 - s) * c₁ + s * u * y) =
        θ * (1 - s) * (c₂ - c₁) := by ring
    rw [halg, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s)] at hdiff
    have hm := mul_le_mul_of_nonneg_left hdiff (pow_nonneg (abs_nonneg θ) 3)
    have hθ4 : |θ| ^ 3 * |θ| = θ ^ 4 := by
      calc |θ| ^ 3 * |θ| = (|θ| ^ 2) ^ 2 := by ring
        _ = θ ^ 4 := by rw [sq_abs]; ring
    calc
      |θ| ^ 3 * ‖Complex.exp (Complex.I * ↑(θ * ((1 - s) * c₂ + s * u * y))) -
          Complex.exp (Complex.I * ↑(θ * ((1 - s) * c₁ + s * u * y)))‖
        ≤ |θ| ^ 3 * (|θ| * (1 - s) * |c₂ - c₁|) := hm
      _ = (|θ| ^ 3 * |θ|) * (1 - s) * |c₂ - c₁| := by ring
      _ = θ ^ 4 * (1 - s) * |c₂ - c₁| := by rw [hθ4]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s : ℝ => θ ^ 4 * |c₂ - c₁| * (s ^ 1 * (1 - s) ^ 2))
    (by norm_num : (0 : ℝ) ≤ 1) ?_
    ((show Continuous (fun s : ℝ => θ ^ 4 * |c₂ - c₁| * (s ^ 1 * (1 - s) ^ 2)) by
      fun_prop).intervalIntegrable 0 1)).trans ?_
  · refine Filter.Eventually.of_forall fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have h1s : 0 ≤ (1 - s) * s := mul_nonneg (by linarith) hs0
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1s]
    have hm := mul_le_mul_of_nonneg_left (hinner_diff s hs1) h1s
    linarith
  · rw [intervalIntegral.integral_const_mul, beta_nat_integral 1 2]
    norm_num [Nat.factorial]
    linarith

private theorem continuous_n4HermiteGenocchi_y (θ c : ℝ) :
    Continuous (fun y : ℝ => n4HermiteGenocchi θ c y) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let L : ℝ := θ ^ 4 / 24 + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun y hy => ?_⟩
  rw [Complex.dist_eq]
  have hdist : |y - y₀| < ε / L := Real.dist_eq y y₀ ▸ hy
  calc
    ‖n4HermiteGenocchi θ c y - n4HermiteGenocchi θ c y₀‖
      ≤ θ ^ 4 / 24 * |y - y₀| := norm_n4HermiteGenocchi_sub_y_le θ c y₀ y
    _ ≤ L * |y - y₀| := by dsimp [L]; nlinarith [abs_nonneg (y - y₀)]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

@[fun_prop]
theorem measurable_n4HermiteKernel (P : ProbabilityMeasure ℝ) (q : ℝ) :
    Measurable (n4HermiteKernel P q) := by
  have heq : n4HermiteKernel P q =
      Set.piecewise (Ioi (0 : ℝ))
        (fun x : ℝ => n4HermiteGenocchi q (n4RefB P) x)
        (Set.piecewise (Iio (0 : ℝ))
          (fun x : ℝ => n4HermiteGenocchi (-q) (n4RefA P) (-x))
          (fun _ : ℝ => n4HermiteGenocchi 0 0 0)) := by
    funext x
    unfold n4HermiteKernel realSign n4ScaleC
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnp : ¬ 0 < x := not_lt.mpr hx.le
      have hni : x ∉ Ioi (0 : ℝ) := hnp
      have hmem : x ∈ Iio (0 : ℝ) := hx
      simp [Set.piecewise, hnp, hni, hx, hmem, abs_of_neg hx]
    · simp [Set.piecewise]
    · have hmem : x ∈ Ioi (0 : ℝ) := hx
      simp [Set.piecewise, hx, hmem, abs_of_pos hx]
  rw [heq]
  exact Measurable.piecewise measurableSet_Ioi
    (continuous_n4HermiteGenocchi_y q (n4RefB P)).measurable
    (Measurable.piecewise measurableSet_Iio
      ((continuous_n4HermiteGenocchi_y (-q) (n4RefA P)).comp continuous_neg).measurable
      measurable_const)

/-- Hermite–Genocchi radial coefficient `b_m(q, R_*) = q^{m+3} R_*^m / (m + 3)!` defined by the
manuscript recurrence `b_0 = q^3 / 6`, `b_{m+1} = b_m q R_* / (m + 4)`
(`main.tex`, line 2457). -/
def n4HGPolyB (q Rstar : ℝ) : ℕ → ℝ
  | 0 => q ^ 3 / 6
  | m + 1 => n4HGPolyB q Rstar m * (q * Rstar) / ((m + 4 : ℕ) : ℝ)

/-- Hermite–Genocchi spatial polynomial `h_m(R_*, c, y)` defined by the manuscript recurrence
`h_0 = 1`, `h_{m+1} = (y / R_*) h_m + (m + 2) (c / R_*)^{m+1}` (`main.tex`, line 2458). -/
def n4HGPolyH (Rstar c y : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => (y / Rstar) * n4HGPolyH Rstar c y m + ((m + 2 : ℕ) : ℝ) * (c / Rstar) ^ (m + 1)

private theorem n4HGPolyB_closed (q Rstar : ℝ) (m : ℕ) :
    n4HGPolyB q Rstar m = q ^ (m + 3) * Rstar ^ m / ((m + 3).factorial : ℝ) := by
  induction m with
  | zero =>
    norm_num [n4HGPolyB, Nat.factorial]
  | succ m ih =>
    unfold n4HGPolyB
    rw [ih]
    have hidx : m + 1 + 3 = (m + 3) + 1 := by omega
    rw [hidx, pow_succ q (m + 3), pow_succ Rstar m, Nat.factorial_succ (m + 3), Nat.cast_mul]
    have hm4 : ((m + 4 : ℕ) : ℝ) = (((m + 3) + 1 : ℕ) : ℝ) := by norm_cast
    rw [hm4]
    have hne1 : (((m + 3) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((m + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 3))
    generalize ((m + 3).factorial : ℝ) = F3 at *
    field_simp [hne1, hne2]

private theorem pow_mul_n4HGPolyH_eq_sum {Rstar : ℝ} (hR : Rstar ≠ 0) (c y : ℝ) (m : ℕ) :
    Rstar ^ m * n4HGPolyH Rstar c y m =
      ∑ k ∈ Finset.range (m + 1), ((m - k + 1 : ℕ) : ℝ) * c ^ (m - k) * y ^ k := by
  induction m with
  | zero =>
    simp [n4HGPolyH]
  | succ m ih =>
    unfold n4HGPolyH
    have hlhs : Rstar ^ (m + 1) *
        (y / Rstar * n4HGPolyH Rstar c y m + ((m + 2 : ℕ) : ℝ) * (c / Rstar) ^ (m + 1)) =
        y * (Rstar ^ m * n4HGPolyH Rstar c y m) + ((m + 2 : ℕ) : ℝ) * c ^ (m + 1) := by
      rw [pow_succ Rstar m, div_pow]
      have hpowR : Rstar ^ m * Rstar = Rstar ^ (m + 1) := (pow_succ Rstar m).symm
      field_simp [hR]
      rw [pow_succ Rstar m]
      ring
    rw [hlhs, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub, pow_succ y k]
    ring

private theorem hg_inner_poly_integral (c y s : ℝ) (m : ℕ) :
    (∫ u in (0 : ℝ)..1, ((1 - s) * c + s * u * y) ^ m) =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * c ^ (m - k) * y ^ k / ((k + 1 : ℕ) : ℝ) *
          (s ^ k * (1 - s) ^ (m - k)) := by
  have hexp : (fun u : ℝ => ((1 - s) * c + s * u * y) ^ m) =
      fun u : ℝ => ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * c ^ (m - k) * y ^ k * (s ^ k * (1 - s) ^ (m - k))) * u ^ k := by
    funext u
    rw [add_comm ((1 - s) * c) (s * u * y), add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow, mul_pow]
    ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have hu : (∫ u in (0 : ℝ)..1, u ^ k) = (∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ 0) := by simp
    rw [hu, beta_nat_integral k 0]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_zero, Nat.factorial_succ,
      Nat.cast_mul]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hkf, hk1]
  · intro k _
    exact (show Continuous (fun u : ℝ =>
      ((m.choose k : ℝ) * c ^ (m - k) * y ^ k * (s ^ k * (1 - s) ^ (m - k))) * u ^ k) by
      fun_prop).intervalIntegrable 0 1

private theorem hg_moment_integral (c y : ℝ) (m : ℕ) :
    (∫ s in (0 : ℝ)..1, (1 - s) * s *
        (∫ u in (0 : ℝ)..1, ((1 - s) * c + s * u * y) ^ m)) =
      (m.factorial : ℝ) / ((m + 3).factorial : ℝ) *
        ∑ k ∈ Finset.range (m + 1), ((m - k + 1 : ℕ) : ℝ) * c ^ (m - k) * y ^ k := by
  have hrew : (fun s : ℝ => (1 - s) * s * (∫ u in (0 : ℝ)..1, ((1 - s) * c + s * u * y) ^ m)) =
      fun s : ℝ => ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * c ^ (m - k) * y ^ k / ((k + 1 : ℕ) : ℝ)) *
          (s ^ (k + 1) * (1 - s) ^ (m - k + 1)) := by
    funext s
    rw [hg_inner_poly_integral c y s m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ s k, pow_succ (1 - s) (m - k)]
    ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul, beta_nat_integral (k + 1) (m - k + 1)]
    have hidx : k + 1 + (m - k + 1) + 1 = m + 3 := by omega
    rw [hidx]
    have hchoose : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm3 : ((m + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 3))
    rw [Nat.factorial_succ k, Nat.factorial_succ (m - k), Nat.cast_mul, Nat.cast_mul]
    field_simp [hk1, hm3]
    linear_combination (c ^ (m - k) * y ^ k) * hchoose
  · intro k _
    exact (show Continuous (fun s : ℝ =>
      ((m.choose k : ℝ) * c ^ (m - k) * y ^ k / ((k + 1 : ℕ) : ℝ)) *
        (s ^ (k + 1) * (1 - s) ^ (m - k + 1))) by fun_prop).intervalIntegrable 0 1

private theorem hg_complex_term_outer_eq (θ c y : ℝ) (m : ℕ) (s : ℝ) :
    (((1 - s) * s : ℝ) : ℂ) *
      (∫ u in (0 : ℝ)..1,
        (Complex.I * (θ : ℂ)) ^ 3 *
          ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
            (m.factorial : ℂ))) =
    ((Complex.I * (θ : ℂ)) ^ (m + 3) / (m.factorial : ℂ)) *
      (((1 - s) * s * (∫ u in (0 : ℝ)..1, ((1 - s) * c + s * u * y) ^ m) : ℝ) : ℂ) := by
  have hf : (fun u : ℝ =>
      (Complex.I * (θ : ℂ)) ^ 3 *
        ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
          (m.factorial : ℂ))) =
      fun u : ℝ => ((Complex.I * (θ : ℂ)) ^ (m + 3) / (m.factorial : ℂ)) *
        ((((1 - s) * c + s * u * y) ^ m : ℝ) : ℂ) := by
    funext u
    have hpow : (Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m =
        (Complex.I * (θ : ℂ)) ^ m * ((((1 - s) * c + s * u * y) ^ m : ℝ) : ℂ) := by
      push_cast
      rw [← mul_assoc Complex.I (θ : ℂ), mul_pow]
    rw [hpow, pow_add (Complex.I * (θ : ℂ)) m 3]
    ring
  rw [hf, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  push_cast
  ring

private theorem continuous_hg_complex_term_outer (θ c y : ℝ) (m : ℕ) :
    Continuous (fun s : ℝ => (((1 - s) * s : ℝ) : ℂ) *
      (∫ u in (0 : ℝ)..1,
        (Complex.I * (θ : ℂ)) ^ 3 *
          ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
            (m.factorial : ℂ)))) := by
  have heq : (fun s : ℝ => (((1 - s) * s : ℝ) : ℂ) *
      (∫ u in (0 : ℝ)..1,
        (Complex.I * (θ : ℂ)) ^ 3 *
          ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
            (m.factorial : ℂ)))) =
      fun s : ℝ => ((Complex.I * (θ : ℂ)) ^ (m + 3) / (m.factorial : ℂ)) *
        (((1 - s) * s *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * c ^ (m - k) * y ^ k / ((k + 1 : ℕ) : ℝ) *
              (s ^ k * (1 - s) ^ (m - k)) : ℝ) : ℂ) := by
    funext s
    rw [hg_complex_term_outer_eq, hg_inner_poly_integral]
  rw [heq]
  fun_prop

/-- **Hermite–Genocchi finite series enclosure (`main.tex`, lines 2451–2458):**
for `0 < R_*`, `0 ≤ q`, `0 ≤ c ≤ R_*`, `0 ≤ y ≤ R_*`, and any truncation degree `M : ℕ`,
`‖n4HermiteGenocchi (σ * q) c y - ∑_{m=0}^M (i σ)^{m+3} b_m(q, R_*) h_m(R_*, c, y)‖ ≤ (q^3 / 6) (q R_*)^{M+1} / (M + 1)!`
whenever `|σ| ≤ 1`. -/
theorem norm_n4HermiteGenocchi_sub_sum_le {q Rstar σ c y : ℝ} (hR : 0 < Rstar)
    (hq : 0 ≤ q) (hσ : |σ| ≤ 1) (hc0 : 0 ≤ c) (hcR : c ≤ Rstar)
    (hy0 : 0 ≤ y) (hyR : y ≤ Rstar) (M : ℕ) :
    ‖n4HermiteGenocchi (σ * q) c y -
        ∑ m ∈ Finset.range (M + 1),
          (Complex.I * (σ : ℂ)) ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) *
            (n4HGPolyH Rstar c y m : ℂ)‖ ≤
      q ^ 3 / 6 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  let θ : ℝ := σ * q
  have hterm : ∀ m : ℕ,
      (Complex.I * (σ : ℂ)) ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) *
          (n4HGPolyH Rstar c y m : ℂ) =
        ∫ s in (0 : ℝ)..1, (((1 - s) * s : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
                (m.factorial : ℂ))) := by
    intro m
    have hreal := hg_moment_integral c y m
    rw [← pow_mul_n4HGPolyH_eq_sum hR.ne' c y m] at hreal
    have houter_eq :
        (fun s : ℝ => (((1 - s) * s : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
                (m.factorial : ℂ)))) =
        fun s : ℝ => ((Complex.I * (θ : ℂ)) ^ (m + 3) / (m.factorial : ℂ)) *
          (((1 - s) * s * (∫ u in (0 : ℝ)..1, ((1 - s) * c + s * u * y) ^ m) : ℝ) : ℂ) :=
      funext (hg_complex_term_outer_eq θ c y m)
    rw [houter_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      hreal, n4HGPolyB_closed]
    have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm3f : ((m + 3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow_θ : (Complex.I * (θ : ℂ)) ^ (m + 3) =
        (Complex.I * (σ : ℂ)) ^ (m + 3) * ((q : ℂ) ^ (m + 3)) := by
      dsimp [θ]
      push_cast
      rw [← mul_assoc Complex.I (σ : ℂ) (q : ℂ), mul_pow]
    rw [hpow_θ]
    push_cast
    field_simp [hmf, hm3f]
  have hsum_eq :
      n4HermiteGenocchi (σ * q) c y -
          ∑ m ∈ Finset.range (M + 1),
            (Complex.I * (σ : ℂ)) ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) *
              (n4HGPolyH Rstar c y m : ℂ) =
        ∫ s in (0 : ℝ)..1, (((1 - s) * s : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              expImagTaylorRem (M + 1) (θ * ((1 - s) * c + s * u * y))) := by
    have hsum_rw :
        (∑ m ∈ Finset.range (M + 1),
          (Complex.I * (σ : ℂ)) ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) *
            (n4HGPolyH Rstar c y m : ℂ)) =
        ∫ s in (0 : ℝ)..1, ∑ m ∈ Finset.range (M + 1),
          (((1 - s) * s : ℝ) : ℂ) *
            (∫ u in (0 : ℝ)..1,
              (Complex.I * (θ : ℂ)) ^ 3 *
                ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
                  (m.factorial : ℂ))) := by
      rw [Finset.sum_congr rfl fun m _ => hterm m,
        ← intervalIntegral.integral_finsetSum fun m _ =>
          (continuous_hg_complex_term_outer θ c y m).intervalIntegrable 0 1]
    rw [hsum_rw]
    unfold n4HermiteGenocchi
    change (∫ s in (0 : ℝ)..1, (((1 - s) * s : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..1,
          (Complex.I * (θ : ℂ)) ^ 3 *
            Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * u * y : ℝ) : ℂ)))) - _ = _
    have hint1 := (continuous_hg_outer θ c y).intervalIntegrable (μ := volume) 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ => ∑ m ∈ Finset.range (M + 1),
        (((1 - s) * s : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..1,
            (Complex.I * (θ : ℂ)) ^ 3 *
              ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
                (m.factorial : ℂ)))) volume 0 1 :=
      (continuous_finsetSum (Finset.range (M + 1)) fun m _ =>
        continuous_hg_complex_term_outer θ c y m).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← Finset.mul_sum, ← mul_sub]
    congr 1
    rw [← intervalIntegral.integral_finsetSum fun m _ =>
      (show Continuous (fun u : ℝ =>
        (Complex.I * (θ : ℂ)) ^ 3 *
          ((Complex.I * ((θ * ((1 - s) * c + s * u * y) : ℝ) : ℂ)) ^ m /
            (m.factorial : ℂ))) by fun_prop).intervalIntegrable 0 1,
      ← intervalIntegral.integral_sub
        ((show Continuous _ by fun_prop).intervalIntegrable 0 1)
        ((show Continuous _ by fun_prop).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← Finset.mul_sum, ← mul_sub]
    congr 1
    unfold expImagTaylorRem
    congr 2
    push_cast
    ring
  rw [hsum_eq]
  have hθ_le : |θ| ≤ q := by
    dsimp [θ]
    rw [abs_mul, abs_of_nonneg hq]
    nlinarith
  have hinner_le : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖∫ u in (0 : ℝ)..1,
          (Complex.I * (θ : ℂ)) ^ 3 *
            expImagTaylorRem (M + 1) (θ * ((1 - s) * c + s * u * y))‖ ≤
        q ^ 3 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
    intro s hs0 hs1
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ : ℝ => q ^ 3 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1) ?_ (continuous_const.intervalIntegrable 0 1)).trans (by simp)
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 := hu.2
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have harg_nn : 0 ≤ (1 - s) * c + s * u * y := by positivity
    have harg_le : (1 - s) * c + s * u * y ≤ Rstar := by
      have huy : u * y ≤ Rstar := by nlinarith
      nlinarith
    have hprod_le : |θ * ((1 - s) * c + s * u * y)| ≤ q * Rstar := by
      rw [abs_mul, abs_of_nonneg harg_nn]
      exact mul_le_mul hθ_le harg_le harg_nn hq
    have hrem := (norm_expImagTaylorRem_le (M + 1) (θ * ((1 - s) * c + s * u * y))).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hprod_le (M + 1)) (by positivity))
    have hpow3 : |θ| ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ_le 3
    calc
      |θ| ^ 3 * ‖expImagTaylorRem (M + 1) (θ * ((1 - s) * c + s * u * y))‖
        ≤ q ^ 3 * ((q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)) :=
          mul_le_mul hpow3 hrem (norm_nonneg _) (pow_nonneg hq 3)
      _ = q ^ 3 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s : ℝ =>
      (q ^ 3 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)) * (s ^ 1 * (1 - s) ^ 1))
    (by norm_num : (0 : ℝ) ≤ 1) ?_
    ((show Continuous (fun s : ℝ =>
      (q ^ 3 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)) * (s ^ 1 * (1 - s) ^ 1)) by
      fun_prop).intervalIntegrable 0 1)).trans ?_
  · refine Filter.Eventually.of_forall fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have h1s : 0 ≤ (1 - s) * s := mul_nonneg (by linarith) hs0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1s]
    have hm := mul_le_mul_of_nonneg_left (hinner_le s hs0 hs1) h1s
    linarith
  · rw [intervalIntegral.integral_const_mul, beta_nat_integral 1 1]
    have hfac : ((1 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ) / ((1 + 1 + 1).factorial : ℝ) =
        1 / 6 := by norm_num [Nat.factorial]
    rw [hfac]
    exact le_of_eq (by ring)

/-! ## 3. Exact Characteristic-Function Defect Identity (`j:finite:n4measure`) -/

private theorem hermite_weighted_exp_integral (θ c Δ : ℝ) :
    ((Δ ^ 2 : ℝ) : ℂ) *
        (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
          Complex.exp (Complex.I * (θ : ℂ) * ((c + s * Δ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (θ : ℂ) * ((c + Δ : ℝ) : ℂ)) -
        (1 + Complex.I * (θ : ℂ) * (Δ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * (c : ℂ)) := by
  let Φ : ℝ → ℂ := fun s =>
    (1 + Complex.I * (θ : ℂ) * ((1 - s : ℝ) : ℂ) * (Δ : ℂ)) *
      Complex.exp (Complex.I * (θ : ℂ) * ((c + s * Δ : ℝ) : ℂ))
  have hd : ∀ s : ℝ, HasDerivAt Φ
      (((Δ ^ 2 : ℝ) : ℂ) * (((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
        Complex.exp (Complex.I * (θ : ℂ) * ((c + s * Δ : ℝ) : ℂ)))) s := by
    intro s
    have hofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      simpa only [Complex.ofRealCLM_apply] using! Complex.ofRealCLM.hasDerivAt (x := s)
    have h1 : HasDerivAt
        (fun t : ℝ => 1 + Complex.I * (θ : ℂ) * ((1 : ℂ) - (t : ℂ)) * (Δ : ℂ))
        (-Complex.I * (θ : ℂ) * (Δ : ℂ)) s := by
      have hsub : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ)) (-1) s := by
        convert hofReal.const_sub (1 : ℂ) using 1
      convert ((hsub.const_mul (Complex.I * (θ : ℂ))).mul_const (Δ : ℂ)).const_add (1 : ℂ) using 1
      ring
    have harg : HasDerivAt
        (fun t : ℝ => Complex.I * (θ : ℂ) * ((c : ℂ) + (t : ℂ) * (Δ : ℂ)))
        (Complex.I * (θ : ℂ) * (Δ : ℂ)) s := by
      have hlin := ((hofReal.mul_const (Δ : ℂ)).const_add (c : ℂ)).const_mul (Complex.I * (θ : ℂ))
      simpa using hlin
    have hexp : HasDerivAt
        (fun t : ℝ => Complex.exp (Complex.I * (θ : ℂ) * ((c + t * Δ : ℝ) : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ) * ((c + s * Δ : ℝ) : ℂ)) *
          (Complex.I * (θ : ℂ) * (Δ : ℂ))) s := by
      have hfun : (fun t : ℝ => Complex.exp (Complex.I * (θ : ℂ) * ((c + t * Δ : ℝ) : ℂ))) =
          fun t : ℝ => Complex.exp (Complex.I * (θ : ℂ) * ((c : ℂ) + (t : ℂ) * (Δ : ℂ))) := by
        funext t; push_cast; rfl
      rw [hfun]
      convert harg.cexp using 1
      push_cast; rfl
    have hΦ_eq : Φ = fun t : ℝ =>
        (1 + Complex.I * (θ : ℂ) * ((1 : ℂ) - (t : ℂ)) * (Δ : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ) * ((c + t * Δ : ℝ) : ℂ)) := by
      funext t; dsimp [Φ]; push_cast; rfl
    rw [hΦ_eq]
    convert h1.mul hexp using 1
    push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous _ by fun_prop).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]
  simp only [Φ, sub_self, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, one_mul, sub_zero,
    Complex.ofReal_one, one_mul]
  ring

/-- Pointwise Hermite interpolation identity on `[0, ∞)` at `(0, c, c)` (`c ≠ 0`):
`y (y - c)^2 r(θ, c, y) = exp(i θ y) - [1 + ((2 (exp(i θ c) - 1) - i θ c exp(i θ c)) / c) y + ((1 - exp(i θ c) + i θ c exp(i θ c)) / c^2) y^2]`. -/
theorem hermiteGenocchi_interpolation_eq (θ : ℝ) {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    ((y * (y - c) ^ 2 : ℝ) : ℂ) * n4HermiteGenocchi θ c y =
      Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) -
        (1 +
          ((2 * (Complex.exp (Complex.I * (θ : ℂ) * (c : ℂ)) - 1) -
              Complex.I * (θ : ℂ) * (c : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (c : ℂ))) /
              (c : ℂ)) * (y : ℂ) +
          ((1 - Complex.exp (Complex.I * (θ : ℂ) * (c : ℂ)) +
              Complex.I * (θ : ℂ) * (c : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (c : ℂ))) /
              (c : ℂ) ^ 2) * (y : ℂ) ^ 2) := by
  have hrew : ((y * (y - c) ^ 2 : ℝ) : ℂ) * n4HermiteGenocchi θ c y =
      (((y - c) ^ 2 : ℝ) : ℂ) * ((y : ℂ) * n4HermiteGenocchi θ c y) := by
    push_cast; ring
  rw [hrew, mul_n4HermiteGenocchi_eq]
  have hf1 : IntervalIntegrable
      (fun s : ℝ => ((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
        Complex.exp (Complex.I * (θ : ℂ) * ((c + s * (y - c) : ℝ) : ℂ))) volume 0 1 :=
    (show Continuous _ by fun_prop).intervalIntegrable 0 1
  have hf2 : IntervalIntegrable
      (fun s : ℝ => ((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
        Complex.exp (Complex.I * (θ : ℂ) * ((c + s * (-c) : ℝ) : ℂ))) volume 0 1 :=
    (show Continuous _ by fun_prop).intervalIntegrable 0 1
  have hsplit :
      (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
        (Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c + s * y : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (θ : ℂ) * (((1 - s) * c : ℝ) : ℂ)))) =
      (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
          Complex.exp (Complex.I * (θ : ℂ) * ((c + s * (y - c) : ℝ) : ℂ))) -
        (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
          Complex.exp (Complex.I * (θ : ℂ) * ((c + s * (-c) : ℝ) : ℂ))) := by
    rw [← intervalIntegral.integral_sub hf1 hf2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have ha1 : (1 - s) * c + s * y = c + s * (y - c) := by ring
    have ha2 : (1 - s) * c = c + s * (-c) := by ring
    rw [ha1, ha2, mul_sub]
  rw [hsplit, mul_sub, hermite_weighted_exp_integral θ c (y - c)]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have h0 := hermite_weighted_exp_integral θ c (-c)
  have hc2 : (((-c) ^ 2 : ℝ) : ℂ) = (c : ℂ) ^ 2 := by push_cast; ring
  have hadd0 : ((c + -c : ℝ) : ℂ) = 0 := by simp
  rw [hc2, hadd0, mul_zero, Complex.exp_zero] at h0
  have hint0 :
      (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2 *
          Complex.exp (Complex.I * (θ : ℂ) * ((c + s * (-c) : ℝ) : ℂ))) =
        (1 - (1 + Complex.I * (θ : ℂ) * ((-c : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ) * (c : ℂ))) / (c : ℂ) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc0)
    rw [h0]
    field_simp [hc0]
  rw [hint0]
  have hadd_y : ((c + (y - c) : ℝ) : ℂ) = (y : ℂ) := by push_cast; ring
  rw [hadd_y]
  push_cast
  field_simp [hc0]
  ring

private theorem integrable_max_pos_D (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => max x 0) (P : Measure ℝ) :=
  hP.integrable_id.sup (integrable_const 0)

private theorem integrable_max_neg_D (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => max (-x) 0) (P : Measure ℝ) :=
  hP.integrable_id.neg.sup (integrable_const 0)

private theorem integrable_max_sq_pos_D (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => max x 0 ^ 2) (P : Measure ℝ) := by
  refine hP.integrable_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx), zero_pow (by decide)]; exact sq_nonneg x

private theorem integrable_max_sq_neg_D (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => max (-x) 0 ^ 2) (P : Measure ℝ) := by
  refine hP.integrable_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx : x ≤ 0
  · rw [max_eq_left (neg_nonneg.mpr hx)]; ring_nf; exact le_rfl
  · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hx)), zero_pow (by decide)]; exact sq_nonneg x

private theorem integral_lin6_D {μ : Measure ℝ}
    {f₁ f₂ f₃ f₄ f₅ f₆ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ)
    (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ x : ℝ, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x + c₆ * f₆ x) ∂μ) =
      c₁ * (∫ x : ℝ, f₁ x ∂μ) + c₂ * (∫ x : ℝ, f₂ x ∂μ) + c₃ * (∫ x : ℝ, f₃ x ∂μ) +
        c₄ * (∫ x : ℝ, f₄ x ∂μ) + c₅ * (∫ x : ℝ, f₅ x ∂μ) + c₆ * (∫ x : ℝ, f₆ x ∂μ) := by
  have s12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  have s123 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) μ :=
    s12.add (h₃.const_mul c₃)
  have s1234 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) μ :=
    s123.add (h₄.const_mul c₄)
  have s12345 :
      Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x) μ :=
    s1234.add (h₅.const_mul c₅)
  rw [integral_add s12345 (h₆.const_mul c₆),
    integral_add s1234 (h₅.const_mul c₅),
    integral_add s123 (h₄.const_mul c₄),
    integral_add s12 (h₃.const_mul c₃),
    integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem integral_max_neg_eq_D {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x : ℝ, max (-x) 0 ∂(P : Measure ℝ)) = halfAbsMean P := by
  rw [← hP.integral_neg_Iio_eq_halfAbsMean, ← integral_indicator measurableSet_Iio]
  congr 1; funext x
  by_cases hx : x < 0
  · have hxi : x ∈ Iio (0 : ℝ) := hx
    rw [Set.indicator_of_mem hxi, max_eq_left (neg_nonneg.mpr hx.le)]
  · have hxni : x ∉ Iio (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hxni, max_eq_right (neg_nonpos.mpr (not_lt.mp hx))]

private theorem integral_max_sq_pos_eq_D (P : ProbabilityMeasure ℝ) :
    (∫ x : ℝ, max x 0 ^ 2 ∂(P : Measure ℝ)) = posSecondMoment P := by
  unfold posSecondMoment
  rw [← integral_indicator measurableSet_Ioi]
  congr 1; funext x
  by_cases hx : 0 < x
  · have hxi : x ∈ Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_mem hxi, max_eq_left hx.le]
  · have hxni : x ∉ Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hxni, max_eq_right (not_lt.mp hx), zero_pow (by decide)]

private theorem integral_max_sq_neg_eq_D (P : ProbabilityMeasure ℝ) :
    (∫ x : ℝ, max (-x) 0 ^ 2 ∂(P : Measure ℝ)) = negSecondMoment P := by
  unfold negSecondMoment
  rw [← integral_indicator measurableSet_Iio]
  congr 1; funext x
  by_cases hx : x < 0
  · have hxi : x ∈ Iio (0 : ℝ) := hx
    rw [Set.indicator_of_mem hxi, max_eq_left (neg_nonneg.mpr hx.le)]; ring
  · have hxni : x ∉ Iio (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hxni, max_eq_right (neg_nonpos.mpr (not_lt.mp hx)),
      zero_pow (by decide)]

/-- Integrability of `x ↦ (n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P q x` against `P`. -/
theorem StandardizedLaw.integrable_n4Excess_mul_hermiteKernel {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (q : ℝ) :
    Integrable (fun x : ℝ => (n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P q x)
      (P : Measure ℝ) := by
  refine (hP.integrable_n4ExcessIntegrand.mul_const (|q| ^ 3 / 6)).mono'
    (hP.integrable_n4ExcessIntegrand.ofReal.aestronglyMeasurable.mul
      (measurable_n4HermiteKernel P q).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (n4ExcessIntegrand_nonneg P x)]
  exact mul_le_mul_of_nonneg_left (norm_n4HermiteKernel_le P q x) (n4ExcessIntegrand_nonneg P x)

/-- **Characteristic-function defect identity (`j:finite:n4measure`, `main.tex`, line 2408):**
for every standardized law `P` (with arbitrary atoms, covering both `η = 0` and `η > 0`),
`marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q = ∫ x, W(x) r_q(x) ∂P`. -/
theorem marginalCharFun_sub_n4ReferenceLaw_eq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (q : ℝ) :
    marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q =
      ∫ x : ℝ, (n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P q x ∂(P : Measure ℝ) := by
  have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
  have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
  have hu_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  let a : ℝ := n4RefA P
  let b : ℝ := n4RefB P
  let eb : ℂ := Complex.exp (Complex.I * (q : ℂ) * (b : ℂ))
  let ea : ℂ := Complex.exp (-Complex.I * (q : ℂ) * (a : ℂ))
  let cbp1 : ℂ := (2 * (eb - 1) - Complex.I * (q : ℂ) * (b : ℂ) * eb) / (b : ℂ)
  let cbp2 : ℂ := (1 - eb + Complex.I * (q : ℂ) * (b : ℂ) * eb) / (b : ℂ) ^ 2
  let cap1 : ℂ := (2 * (ea - 1) + Complex.I * (q : ℂ) * (a : ℂ) * ea) / (a : ℂ)
  let cap2 : ℂ := (1 - ea - Complex.I * (q : ℂ) * (a : ℂ) * ea) / (a : ℂ) ^ 2
  let H : ℝ → ℂ := fun x =>
    1 + cbp1 * ((max x 0 : ℝ) : ℂ) + cbp2 * ((max x 0 ^ 2 : ℝ) : ℂ) +
      cap1 * ((max (-x) 0 : ℝ) : ℂ) + cap2 * ((max (-x) 0 ^ 2 : ℝ) : ℂ)
  have hpt : ∀ x : ℝ,
      (n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P q x =
        Complex.exp ((q : ℂ) * (x : ℂ) * Complex.I) - H x := by
    intro x
    unfold n4HermiteKernel n4ExcessIntegrand realSign n4ScaleC
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnp : ¬ 0 < x := not_lt.mpr hx.le
      simp only [hnp, ↓reduceIte, hx, abs_of_neg hx,
        max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
      have hneg1 : (-1 : ℝ) * q = -q := by ring
      have h0x : (0 : ℝ) * (0 - n4RefB P) ^ 2 + -x * (-x - n4RefA P) ^ 2 =
          (-x) * (-x - a) ^ 2 := by dsimp [a]; ring
      rw [hneg1, h0x, hermiteGenocchi_interpolation_eq (-q) ha_pos.ne' (-x)]
      dsimp [H, ea, cap1, cap2, a]
      rw [max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
      have hexp1 : Complex.I * ((-q : ℝ) : ℂ) * ((-x : ℝ) : ℂ) =
          (q : ℂ) * (x : ℂ) * Complex.I := by push_cast; ring
      have hexp2 : Complex.I * ((-q : ℝ) : ℂ) * (n4RefA P : ℂ) =
          -Complex.I * (q : ℂ) * (n4RefA P : ℂ) := by push_cast; ring
      rw [hexp1, hexp2]
      push_cast
      ring
    · simp [H]
    · simp only [hx, ↓reduceIte, abs_of_pos hx,
        max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
      have h1q : (1 : ℝ) * q = q := one_mul q
      have hbx : x * (x - n4RefB P) ^ 2 + 0 * (0 - n4RefA P) ^ 2 = x * (x - b) ^ 2 := by
        dsimp [b]; ring
      rw [h1q, hbx, hermiteGenocchi_interpolation_eq q hb_pos.ne' x]
      dsimp [H, eb, cbp1, cbp2, b]
      rw [max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
      have hexp1 : Complex.I * (q : ℂ) * (x : ℂ) = (q : ℂ) * (x : ℂ) * Complex.I := by ring
      rw [hexp1]
      push_cast
      ring
  have hi_exp : Integrable (fun x : ℝ => Complex.exp ((q : ℂ) * (x : ℂ) * Complex.I))
      (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    have he : (q : ℂ) * (x : ℂ) * Complex.I = Complex.I * ((q * x : ℝ) : ℂ) := by push_cast; ring
    rw [he, norm_cexp_I_mul_real]
  have hi_mp : Integrable (fun x : ℝ => ((max x 0 : ℝ) : ℂ)) (P : Measure ℝ) :=
    (integrable_max_pos_D P hP).ofReal
  have hi_mn : Integrable (fun x : ℝ => ((max (-x) 0 : ℝ) : ℂ)) (P : Measure ℝ) :=
    (integrable_max_neg_D P hP).ofReal
  have hi_sp : Integrable (fun x : ℝ => ((max x 0 ^ 2 : ℝ) : ℂ)) (P : Measure ℝ) :=
    (integrable_max_sq_pos_D P hP).ofReal
  have hi_sn : Integrable (fun x : ℝ => ((max (-x) 0 ^ 2 : ℝ) : ℂ)) (P : Measure ℝ) :=
    (integrable_max_sq_neg_D P hP).ofReal
  have h12 : Integrable (fun x : ℝ => (1 : ℂ) + cbp1 * ((max x 0 : ℝ) : ℂ)) (P : Measure ℝ) :=
    (integrable_const (1 : ℂ)).add (hi_mp.const_mul cbp1)
  have h123 : Integrable (fun x : ℝ =>
      (1 : ℂ) + cbp1 * ((max x 0 : ℝ) : ℂ) + cbp2 * ((max x 0 ^ 2 : ℝ) : ℂ)) (P : Measure ℝ) :=
    h12.add (hi_sp.const_mul cbp2)
  have h1234 : Integrable (fun x : ℝ =>
      (1 : ℂ) + cbp1 * ((max x 0 : ℝ) : ℂ) + cbp2 * ((max x 0 ^ 2 : ℝ) : ℂ) +
        cap1 * ((max (-x) 0 : ℝ) : ℂ)) (P : Measure ℝ) :=
    h123.add (hi_mn.const_mul cap1)
  have hi_H : Integrable H (P : Measure ℝ) := h1234.add (hi_sn.const_mul cap2)
  have hint_H : (∫ x : ℝ, H x ∂(P : Measure ℝ)) = marginalCharFun (n4ReferenceLaw P hP) q := by
    have hofR {f : ℝ → ℝ} (hf : Integrable f (P : Measure ℝ)) :
        (∫ x : ℝ, ((f x : ℝ) : ℂ) ∂(P : Measure ℝ)) = ((∫ x : ℝ, f x ∂(P : Measure ℝ) : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using
        ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hf
    dsimp [H]
    rw [integral_add h1234 (hi_sn.const_mul cap2),
      integral_add h123 (hi_mn.const_mul cap1),
      integral_add h12 (hi_sp.const_mul cbp2),
      integral_add (integrable_const (1 : ℂ)) (hi_mp.const_mul cbp1),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hofR (integrable_max_pos_D P hP), hofR (integrable_max_sq_pos_D P hP),
      hofR (integrable_max_neg_D P hP), hofR (integrable_max_sq_neg_D P hP),
      ← halfAbsMean_eq_integral_max P, integral_max_neg_eq_D hP,
      integral_max_sq_pos_eq_D P, integral_max_sq_neg_eq_D P,
      marginalCharFun_n4ReferenceLaw hP q]
    have hc1 : (∫ _ : ℝ, (1 : ℂ) ∂(P : Measure ℝ)) = 1 := by simp
    rw [hc1]
    have hub : posSecondMoment P = b * halfAbsMean P := (div_mul_cancel₀ _ hu_pos.ne').symm
    have hua : negSecondMoment P = a * halfAbsMean P := (div_mul_cancel₀ _ hu_pos.ne').symm
    have hw_eq : n4RefW P = halfAbsMean P / a + halfAbsMean P / b :=
      hP.n4Ref_weights_sum.symm
    rw [hub, hua, hw_eq]
    dsimp [cbp1, cbp2, cap1, cap2, eb, ea, a, b]
    have ha0 : (n4RefA P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hb0 : (n4RefB P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    push_cast
    field_simp [ha0, hb0]
    ring
  have hfun : (fun x : ℝ => (n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P q x) =
      fun x : ℝ => Complex.exp ((q : ℂ) * (x : ℂ) * Complex.I) - H x := funext hpt
  rw [hfun, integral_sub hi_exp hi_H, ← marginalCharFun_apply, hint_H]

/-- **Cubic excess radius (`j:finite:n4measure`, `main.tex`, lines 2408, 2569):**
`‖marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q‖ ≤ (thirdAbsoluteMoment P - n4RefR P) * |q|^3 / 6`. -/
theorem norm_marginalCharFun_sub_n4ReferenceLaw_le_excess {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (q : ℝ) :
    ‖marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q‖ ≤
      (thirdAbsoluteMoment P - n4RefR P) * |q| ^ 3 / 6 := by
  rw [marginalCharFun_sub_n4ReferenceLaw_eq hP q]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : (∫ x : ℝ, ‖(n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P q x‖ ∂(P : Measure ℝ)) ≤
      ∫ x : ℝ, n4ExcessIntegrand P x * (|q| ^ 3 / 6) ∂(P : Measure ℝ) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hP.integrable_n4ExcessIntegrand.mul_const _) (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (n4ExcessIntegrand_nonneg P x)]
    exact mul_le_mul_of_nonneg_left (norm_n4HermiteKernel_le P q x) (n4ExcessIntegrand_nonneg P x)
  rw [integral_mul_const, (integral_n4ExcessIntegrand_eq hP).1] at hle
  linarith

/-- At zero excess (`thirdAbsoluteMoment P = n4RefR P`), `marginalCharFun P = marginalCharFun Q`
(`main.tex`, line 2400). -/
theorem marginalCharFun_eq_n4ReferenceLaw_of_excess_zero {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (hη0 : thirdAbsoluteMoment P = n4RefR P) (q : ℝ) :
    marginalCharFun P q = marginalCharFun (n4ReferenceLaw P hP) q := by
  have h := norm_marginalCharFun_sub_n4ReferenceLaw_le_excess hP q
  rw [hη0, sub_self, zero_mul, zero_div] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-! ## 4. Defect Resource Identities and Unrestricted `$k_0$` Radius -/

/-- **`$k_0$` resource identity (`main.tex`, line 2416):**
`∫_{x ≠ 0} (1 - |x| / c(x))^2 dP = (1 - n4RefW P) - P{0} ≤ 1 - n4RefW P`. -/
theorem integral_n4ResourceK0_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x in {x : ℝ | x ≠ 0}, (1 - |x| / n4ScaleC P x) ^ 2 ∂(P : Measure ℝ)) =
      (1 - n4RefW P) - (P : Measure ℝ).real {0} ∧
    (∫ x in {x : ℝ | x ≠ 0}, (1 - |x| / n4ScaleC P x) ^ 2 ∂(P : Measure ℝ)) ≤
      1 - n4RefW P := by
  have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
  have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
  have hu_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hmeas_ne : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
  have hfun : Set.indicator {x : ℝ | x ≠ 0} (fun x : ℝ => (1 - |x| / n4ScaleC P x) ^ 2) =
      fun x : ℝ =>
        1 * (1 : ℝ) + (-1) * Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ) x +
          (-(2 / n4RefB P)) * max x 0 + (1 / n4RefB P ^ 2) * max x 0 ^ 2 +
          (-(2 / n4RefA P)) * max (-x) 0 + (1 / n4RefA P ^ 2) * max (-x) 0 ^ 2 := by
    funext x
    unfold n4ScaleC
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hne : x ∈ {x : ℝ | x ≠ 0} := hx.ne
      have hn0 : x ∉ ({0} : Set ℝ) := hx.ne
      have hnp : ¬ 0 < x := not_lt.mpr hx.le
      simp only [Set.indicator_of_mem hne, Set.indicator_of_notMem hn0, hnp, ↓reduceIte, hx,
        abs_of_neg hx, max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
      field_simp [ha_pos.ne']
      ring
    · simp
    · have hne : x ∈ {x : ℝ | x ≠ 0} := hx.ne'
      have hn0 : x ∉ ({0} : Set ℝ) := hx.ne'
      simp only [Set.indicator_of_mem hne, Set.indicator_of_notMem hn0, hx, ↓reduceIte,
        abs_of_pos hx, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
      field_simp [hb_pos.ne']
      ring
  have hi_0 : Integrable (Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) (P : Measure ℝ) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)
  have hid : (∫ x in {x : ℝ | x ≠ 0}, (1 - |x| / n4ScaleC P x) ^ 2 ∂(P : Measure ℝ)) =
      (1 - n4RefW P) - (P : Measure ℝ).real {0} := by
    rw [← integral_indicator hmeas_ne, hfun,
      integral_lin6_D (integrable_const (1 : ℝ)) hi_0
        (integrable_max_pos_D P hP) (integrable_max_sq_pos_D P hP)
        (integrable_max_neg_D P hP) (integrable_max_sq_neg_D P hP),
      integral_indicator_one (measurableSet_singleton 0),
      ← halfAbsMean_eq_integral_max P, integral_max_neg_eq_D hP,
      integral_max_sq_pos_eq_D P, integral_max_sq_neg_eq_D P]
    have hc1 : (∫ _ : ℝ, (1 : ℝ) ∂(P : Measure ℝ)) = 1 := by simp
    rw [hc1]
    have hub : posSecondMoment P = n4RefB P * halfAbsMean P := (div_mul_cancel₀ _ hu_pos.ne').symm
    have hua : negSecondMoment P = n4RefA P * halfAbsMean P := (div_mul_cancel₀ _ hu_pos.ne').symm
    rw [hub, hua, ← hP.n4Ref_weights_sum]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  exact ⟨hid, by linarith [measureReal_nonneg (μ := (P : Measure ℝ)) (s := {0})]⟩

/-- **Unrestricted `$k_0$` characteristic-function radius (`main.tex`, lines 2570–2571):**
`‖marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q‖ ≤ max(a, b)^2 (1 - w) q^2`
for every standardized law `P` and every `q : ℝ`. -/
theorem norm_marginalCharFun_sub_n4ReferenceLaw_le_k0 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (q : ℝ) :
    ‖marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q‖ ≤
      max (n4RefA P) (n4RefB P) ^ 2 * (1 - n4RefW P) * q ^ 2 := by
  have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
  have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
  have hmeas_ne : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
  let M : ℝ := max (n4RefA P) (n4RefB P)
  have hi_k0 : Integrable
      (Set.indicator {x : ℝ | x ≠ 0} (fun x : ℝ => (1 - |x| / n4ScaleC P x) ^ 2))
      (P : Measure ℝ) := by
    have hfun : Set.indicator {x : ℝ | x ≠ 0} (fun x : ℝ => (1 - |x| / n4ScaleC P x) ^ 2) =
        fun x : ℝ =>
          (1 : ℝ) - Set.indicator ({0} : Set ℝ) 1 x -
            (2 / n4RefB P) * max x 0 + (1 / n4RefB P ^ 2) * max x 0 ^ 2 -
            (2 / n4RefA P) * max (-x) 0 + (1 / n4RefA P ^ 2) * max (-x) 0 ^ 2 := by
      funext x
      unfold n4ScaleC
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hne : x ∈ {x : ℝ | x ≠ 0} := hx.ne
        have hn0 : x ∉ ({0} : Set ℝ) := hx.ne
        have hnp : ¬ 0 < x := not_lt.mpr hx.le
        simp only [Set.indicator_of_mem hne, Set.indicator_of_notMem hn0, hnp, ↓reduceIte, hx,
          abs_of_neg hx, max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
        field_simp [ha_pos.ne']; ring
      · simp
      · have hne : x ∈ {x : ℝ | x ≠ 0} := hx.ne'
        have hn0 : x ∉ ({0} : Set ℝ) := hx.ne'
        simp only [Set.indicator_of_mem hne, Set.indicator_of_notMem hn0, hx, ↓reduceIte,
          abs_of_pos hx, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
        field_simp [hb_pos.ne']; ring
    rw [hfun]
    exact (((((integrable_const (1 : ℝ)).sub
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0))).sub
      ((integrable_max_pos_D P hP).const_mul _)).add
      ((integrable_max_sq_pos_D P hP).const_mul _)).sub
      ((integrable_max_neg_D P hP).const_mul _)).add
      ((integrable_max_sq_neg_D P hP).const_mul _)
  rw [marginalCharFun_sub_n4ReferenceLaw_eq hP q]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ x : ℝ,
      ‖(n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P q x‖ ≤
        M ^ 2 * q ^ 2 *
          Set.indicator {x : ℝ | x ≠ 0} (fun y : ℝ => (1 - |y| / n4ScaleC P y) ^ 2) x := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (n4ExcessIntegrand_nonneg P x)]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hne : x ∈ {y : ℝ | y ≠ 0} := hx.ne
      have hnp : ¬ 0 < x := not_lt.mpr hx.le
      rw [Set.indicator_of_mem hne]
      unfold n4ExcessIntegrand n4ScaleC
      simp only [hnp, ↓reduceIte, hx, abs_of_neg hx,
        max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
      have hquad := abs_mul_norm_n4HermiteKernel_le P q x
      rw [abs_of_neg hx] at hquad
      have hfac : (0 * (0 - n4RefB P) ^ 2 + -x * (-x - n4RefA P) ^ 2) *
          ‖n4HermiteKernel P q x‖ =
          n4RefA P ^ 2 * (1 - -x / n4RefA P) ^ 2 * (-x * ‖n4HermiteKernel P q x‖) := by
        field_simp [ha_pos.ne']
        ring
      rw [hfac]
      have haM : n4RefA P ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha_pos.le (le_max_left _ _) 2
      have hm1 := mul_le_mul_of_nonneg_left hquad
        (mul_nonneg (sq_nonneg (n4RefA P)) (sq_nonneg (1 - -x / n4RefA P)))
      have hm2 := mul_le_mul_of_nonneg_right haM
        (mul_nonneg (sq_nonneg (1 - -x / n4RefA P)) (sq_nonneg q))
      linarith
    · simp [n4ExcessIntegrand]
    · have hne : x ∈ {y : ℝ | y ≠ 0} := hx.ne'
      rw [Set.indicator_of_mem hne]
      unfold n4ExcessIntegrand n4ScaleC
      simp only [hx, ↓reduceIte, abs_of_pos hx,
        max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
      have hquad := abs_mul_norm_n4HermiteKernel_le P q x
      rw [abs_of_pos hx] at hquad
      have hfac : (x * (x - n4RefB P) ^ 2 + 0 * (0 - n4RefA P) ^ 2) *
          ‖n4HermiteKernel P q x‖ =
          n4RefB P ^ 2 * (1 - x / n4RefB P) ^ 2 * (x * ‖n4HermiteKernel P q x‖) := by
        field_simp [hb_pos.ne']
        ring
      rw [hfac]
      have hbM : n4RefB P ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hb_pos.le (le_max_right _ _) 2
      have hm1 := mul_le_mul_of_nonneg_left hquad
        (mul_nonneg (sq_nonneg (n4RefB P)) (sq_nonneg (1 - x / n4RefB P)))
      have hm2 := mul_le_mul_of_nonneg_right hbM
        (mul_nonneg (sq_nonneg (1 - x / n4RefB P)) (sq_nonneg q))
      linarith
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hi_k0.const_mul (M ^ 2 * q ^ 2)) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_indicator hmeas_ne] at hmono
  have hk0_le := (integral_n4ResourceK0_eq hP).2
  have hm := mul_le_mul_of_nonneg_left hk0_le (mul_nonneg (sq_nonneg M) (sq_nonneg q))
  dsimp [M] at hmono hm
  linarith

/-- **Positive-side `$k_2$` resource identity (`main.tex`, line 2417):**
`∫_{0 < x, x ≠ b} x dP = halfAbsMean P - b * P{b} ≤ halfAbsMean P`. -/
theorem integral_n4ResourceK2_pos_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x in {x : ℝ | 0 < x ∧ x ≠ n4RefB P}, x ∂(P : Measure ℝ)) =
      halfAbsMean P - n4RefB P * (P : Measure ℝ).real {n4RefB P} ∧
    (∫ x in {x : ℝ | 0 < x ∧ x ≠ n4RefB P}, x ∂(P : Measure ℝ)) ≤ halfAbsMean P := by
  have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
  have hmeas : MeasurableSet {x : ℝ | 0 < x ∧ x ≠ n4RefB P} :=
    measurableSet_Ioi.inter (measurableSet_singleton (n4RefB P)).compl
  have hfun : Set.indicator {x : ℝ | 0 < x ∧ x ≠ n4RefB P} (fun x : ℝ => x) =
      fun x : ℝ => max x 0 - n4RefB P * Set.indicator ({n4RefB P} : Set ℝ) 1 x := by
    funext x
    by_cases hxb : x = n4RefB P
    · subst hxb
      have hni : n4RefB P ∉ {x : ℝ | 0 < x ∧ x ≠ n4RefB P} := fun h => h.2 rfl
      rw [Set.indicator_of_notMem hni, Set.indicator_of_mem (mem_singleton _),
        Pi.one_apply, mul_one, max_eq_left hb_pos.le, sub_self]
    · have hnb : x ∉ ({n4RefB P} : Set ℝ) := hxb
      rw [Set.indicator_of_notMem hnb, mul_zero, sub_zero]
      by_cases hx : 0 < x
      · have hm : x ∈ {y : ℝ | 0 < y ∧ y ≠ n4RefB P} := ⟨hx, hxb⟩
        rw [Set.indicator_of_mem hm, max_eq_left hx.le]
      · have hnm : x ∉ {y : ℝ | 0 < y ∧ y ≠ n4RefB P} := fun h => hx h.1
        rw [Set.indicator_of_notMem hnm, max_eq_right (not_lt.mp hx)]
  have hi_ind : Integrable (Set.indicator ({n4RefB P} : Set ℝ) (1 : ℝ → ℝ)) (P : Measure ℝ) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)
  have hid : (∫ x in {x : ℝ | 0 < x ∧ x ≠ n4RefB P}, x ∂(P : Measure ℝ)) =
      halfAbsMean P - n4RefB P * (P : Measure ℝ).real {n4RefB P} := by
    rw [← integral_indicator hmeas, hfun,
      integral_sub (integrable_max_pos_D P hP) (hi_ind.const_mul _),
      integral_const_mul, integral_indicator_one (measurableSet_singleton _),
      ← halfAbsMean_eq_integral_max P]
  exact ⟨hid, by
    have hnn := mul_nonneg hb_pos.le (measureReal_nonneg (μ := (P : Measure ℝ)) (s := {n4RefB P}))
    linarith⟩

/-- **Negative-side `$k_2$` resource identity (`main.tex`, line 2417):**
`∫_{x < 0, x ≠ -a} (-x) dP = halfAbsMean P - a * P{-a} ≤ halfAbsMean P`. -/
theorem integral_n4ResourceK2_neg_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x in {x : ℝ | x < 0 ∧ x ≠ -n4RefA P}, (-x) ∂(P : Measure ℝ)) =
      halfAbsMean P - n4RefA P * (P : Measure ℝ).real {-n4RefA P} ∧
    (∫ x in {x : ℝ | x < 0 ∧ x ≠ -n4RefA P}, (-x) ∂(P : Measure ℝ)) ≤ halfAbsMean P := by
  have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
  have hmeas : MeasurableSet {x : ℝ | x < 0 ∧ x ≠ -n4RefA P} :=
    measurableSet_Iio.inter (measurableSet_singleton (-n4RefA P)).compl
  have hfun : Set.indicator {x : ℝ | x < 0 ∧ x ≠ -n4RefA P} (fun x : ℝ => -x) =
      fun x : ℝ => max (-x) 0 - n4RefA P * Set.indicator ({-n4RefA P} : Set ℝ) 1 x := by
    funext x
    by_cases hxa : x = -n4RefA P
    · subst hxa
      have hni : -n4RefA P ∉ {x : ℝ | x < 0 ∧ x ≠ -n4RefA P} := fun h => h.2 rfl
      rw [Set.indicator_of_notMem hni, Set.indicator_of_mem (mem_singleton _),
        Pi.one_apply, mul_one, neg_neg, max_eq_left ha_pos.le, sub_self]
    · have hna : x ∉ ({-n4RefA P} : Set ℝ) := hxa
      rw [Set.indicator_of_notMem hna, mul_zero, sub_zero]
      by_cases hx : x < 0
      · have hm : x ∈ {y : ℝ | y < 0 ∧ y ≠ -n4RefA P} := ⟨hx, hxa⟩
        rw [Set.indicator_of_mem hm, max_eq_left (neg_nonneg.mpr hx.le)]
      · have hnm : x ∉ {y : ℝ | y < 0 ∧ y ≠ -n4RefA P} := fun h => hx h.1
        rw [Set.indicator_of_notMem hnm, max_eq_right (neg_nonpos.mpr (not_lt.mp hx))]
  have hi_ind : Integrable (Set.indicator ({-n4RefA P} : Set ℝ) (1 : ℝ → ℝ)) (P : Measure ℝ) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)
  have hid : (∫ x in {x : ℝ | x < 0 ∧ x ≠ -n4RefA P}, (-x) ∂(P : Measure ℝ)) =
      halfAbsMean P - n4RefA P * (P : Measure ℝ).real {-n4RefA P} := by
    rw [← integral_indicator hmeas, hfun,
      integral_sub (integrable_max_neg_D P hP) (hi_ind.const_mul _),
      integral_const_mul, integral_indicator_one (measurableSet_singleton _),
      integral_max_neg_eq_D hP]
  exact ⟨hid, by
    have hnn := mul_nonneg ha_pos.le (measureReal_nonneg (μ := (P : Measure ℝ)) (s := {-n4RefA P}))
    linarith⟩

/-- **Positive-side `$k_1$` zero-mean identity (`main.tex`, line 2418):**
`∫_{0 < x, x ≠ b} x (x - b) dP = 0`. -/
theorem integral_n4ResourceK1_pos_eq_zero {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x in {x : ℝ | 0 < x ∧ x ≠ n4RefB P}, x * (x - n4RefB P) ∂(P : Measure ℝ)) = 0 := by
  have hu_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hmeas : MeasurableSet {x : ℝ | 0 < x ∧ x ≠ n4RefB P} :=
    measurableSet_Ioi.inter (measurableSet_singleton (n4RefB P)).compl
  have hfun : Set.indicator {x : ℝ | 0 < x ∧ x ≠ n4RefB P}
      (fun x : ℝ => x * (x - n4RefB P)) =
      fun x : ℝ => max x 0 ^ 2 - n4RefB P * max x 0 := by
    funext x
    by_cases hxb : x = n4RefB P
    · subst hxb
      have hni : n4RefB P ∉ {x : ℝ | 0 < x ∧ x ≠ n4RefB P} := fun h => h.2 rfl
      rw [Set.indicator_of_notMem hni, max_eq_left hP.n4RefB_pos.le]
      ring
    · by_cases hx : 0 < x
      · have hm : x ∈ {y : ℝ | 0 < y ∧ y ≠ n4RefB P} := ⟨hx, hxb⟩
        rw [Set.indicator_of_mem hm, max_eq_left hx.le]
        ring
      · have hnm : x ∉ {y : ℝ | 0 < y ∧ y ≠ n4RefB P} := fun h => hx h.1
        rw [Set.indicator_of_notMem hnm, max_eq_right (not_lt.mp hx)]
        ring
  rw [← integral_indicator hmeas, hfun,
    integral_sub (integrable_max_sq_pos_D P hP) ((integrable_max_pos_D P hP).const_mul _),
    integral_const_mul, integral_max_sq_pos_eq_D P, ← halfAbsMean_eq_integral_max P]
  unfold n4RefB
  field_simp [hu_pos.ne']
  ring

/-- **Negative-side `$k_1$` zero-mean identity (`main.tex`, line 2418):**
`∫_{x < 0, x ≠ -a} (-x) (-x - a) dP = 0`. -/
theorem integral_n4ResourceK1_neg_eq_zero {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x in {x : ℝ | x < 0 ∧ x ≠ -n4RefA P}, (-x) * (-x - n4RefA P) ∂(P : Measure ℝ)) = 0 := by
  have hu_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hmeas : MeasurableSet {x : ℝ | x < 0 ∧ x ≠ -n4RefA P} :=
    measurableSet_Iio.inter (measurableSet_singleton (-n4RefA P)).compl
  have hfun : Set.indicator {x : ℝ | x < 0 ∧ x ≠ -n4RefA P}
      (fun x : ℝ => (-x) * (-x - n4RefA P)) =
      fun x : ℝ => max (-x) 0 ^ 2 - n4RefA P * max (-x) 0 := by
    funext x
    by_cases hxa : x = -n4RefA P
    · subst hxa
      have hni : -n4RefA P ∉ {x : ℝ | x < 0 ∧ x ≠ -n4RefA P} := fun h => h.2 rfl
      rw [Set.indicator_of_notMem hni, neg_neg, max_eq_left hP.n4RefA_pos.le]
      ring
    · by_cases hx : x < 0
      · have hm : x ∈ {y : ℝ | y < 0 ∧ y ≠ -n4RefA P} := ⟨hx, hxa⟩
        rw [Set.indicator_of_mem hm, max_eq_left (neg_nonneg.mpr hx.le)]
        ring
      · have hnm : x ∉ {y : ℝ | y < 0 ∧ y ≠ -n4RefA P} := fun h => hx h.1
        rw [Set.indicator_of_notMem hnm, max_eq_right (neg_nonpos.mpr (not_lt.mp hx))]
        ring
  rw [← integral_indicator hmeas, hfun,
    integral_sub (integrable_max_sq_neg_D P hP) ((integrable_max_neg_D P hP).const_mul _),
    integral_const_mul, integral_max_sq_neg_eq_D P, integral_max_neg_eq_D hP]
  unfold n4RefA
  field_simp [hu_pos.ne']
  ring

/-! ## 5. Five-Price Resource Pricing (`j:finite:n4priced`) -/

/-- **General five-price defect pricing lemma (`j:finite:n4priced`, `main.tex`, lines 2436–2445):**
for any observable `Φ : ℝ → ℝ` integrable against `W dP`, if `|X| ≤ R_*` `P`-a.e. and `Φ`
satisfies the five-multiplier residual bound `S` on both positive and negative half-lines
`(0, R_*] \ {c_σ}` with `λ_0, λ_+, λ_- ≥ 0`, then
`∫ W(x) Φ(x) dP ≤ (1 - w) λ_0 + u (λ_+ + λ_-) + S (ρ - r)`. -/
theorem integral_n4Excess_mul_le_of_priced {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {Rstar : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ Rstar)
    {Φ : ℝ → ℝ} (hΦ_int : Integrable (fun x : ℝ => n4ExcessIntegrand P x * Φ x) (P : Measure ℝ))
    {lam0 lamPos lamNeg : ℝ} (thetaPos thetaNeg : ℝ) {S : ℝ}
    (hlam0 : 0 ≤ lam0) (hlamPos : 0 ≤ lamPos) (hlamNeg : 0 ≤ lamNeg)
    (hpos : ∀ y : ℝ, 0 < y → y ≤ Rstar → y ≠ n4RefB P →
      Φ y ≤ S + lam0 / (n4RefB P ^ 2 * y) +
        lamPos / (y - n4RefB P) ^ 2 + thetaPos / (y - n4RefB P))
    (hneg : ∀ y : ℝ, 0 < y → y ≤ Rstar → y ≠ n4RefA P →
      Φ (-y) ≤ S + lam0 / (n4RefA P ^ 2 * y) +
        lamNeg / (y - n4RefA P) ^ 2 + thetaNeg / (y - n4RefA P)) :
    (∫ x : ℝ, n4ExcessIntegrand P x * Φ x ∂(P : Measure ℝ)) ≤
      (1 - n4RefW P) * lam0 + halfAbsMean P * (lamPos + lamNeg) +
        S * (thirdAbsoluteMoment P - n4RefR P) := by
  have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
  have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
  let S0 : Set ℝ := {x : ℝ | x ≠ 0}
  let Spos : Set ℝ := {x : ℝ | 0 < x ∧ x ≠ n4RefB P}
  let Sneg : Set ℝ := {x : ℝ | x < 0 ∧ x ≠ -n4RefA P}
  let g0 : ℝ → ℝ := Set.indicator S0 (fun x => (1 - |x| / n4ScaleC P x) ^ 2)
  let g2p : ℝ → ℝ := Set.indicator Spos (fun x => x)
  let g2n : ℝ → ℝ := Set.indicator Sneg (fun x => -x)
  let g1p : ℝ → ℝ := Set.indicator Spos (fun x => x * (x - n4RefB P))
  let g1n : ℝ → ℝ := Set.indicator Sneg (fun x => (-x) * (-x - n4RefA P))
  have hi_g0 : Integrable g0 (P : Measure ℝ) := by
    have hfun : g0 = fun x : ℝ =>
        (1 : ℝ) - Set.indicator ({0} : Set ℝ) 1 x -
          (2 / n4RefB P) * max x 0 + (1 / n4RefB P ^ 2) * max x 0 ^ 2 -
          (2 / n4RefA P) * max (-x) 0 + (1 / n4RefA P ^ 2) * max (-x) 0 ^ 2 := by
      funext x; dsimp [g0, S0]; unfold n4ScaleC
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hne : x ∈ {x : ℝ | x ≠ 0} := hx.ne
        have hn0 : x ∉ ({0} : Set ℝ) := hx.ne
        have hnp : ¬ 0 < x := not_lt.mpr hx.le
        simp only [Set.indicator_of_mem hne, Set.indicator_of_notMem hn0, hnp, ↓reduceIte, hx,
          abs_of_neg hx, max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
        field_simp [ha_pos.ne']; ring
      · simp
      · have hne : x ∈ {x : ℝ | x ≠ 0} := hx.ne'
        have hn0 : x ∉ ({0} : Set ℝ) := hx.ne'
        simp only [Set.indicator_of_mem hne, Set.indicator_of_notMem hn0, hx, ↓reduceIte,
          abs_of_pos hx, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
        field_simp [hb_pos.ne']; ring
    rw [hfun]
    exact (((((integrable_const (1 : ℝ)).sub
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0))).sub
      ((integrable_max_pos_D P hP).const_mul _)).add
      ((integrable_max_sq_pos_D P hP).const_mul _)).sub
      ((integrable_max_neg_D P hP).const_mul _)).add
      ((integrable_max_sq_neg_D P hP).const_mul _)
  have hm_pos : MeasurableSet Spos :=
    measurableSet_Ioi.inter (measurableSet_singleton (n4RefB P)).compl
  have hm_neg : MeasurableSet Sneg :=
    measurableSet_Iio.inter (measurableSet_singleton (-n4RefA P)).compl
  have hi_g2p : Integrable g2p (P : Measure ℝ) := hP.integrable_id.indicator hm_pos
  have hi_g2n : Integrable g2n (P : Measure ℝ) := hP.integrable_id.neg.indicator hm_neg
  have hi_g1p : Integrable g1p (P : Measure ℝ) := by
    have hsub : Integrable (fun x : ℝ => x ^ 2 - n4RefB P * x) (P : Measure ℝ) :=
      hP.integrable_sq.sub (hP.integrable_id.const_mul _)
    have heq : g1p = Set.indicator Spos (fun x : ℝ => x ^ 2 - n4RefB P * x) := by
      funext x; dsimp [g1p]; by_cases hm : x ∈ Spos
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; ring
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
    rw [heq]; exact hsub.indicator hm_pos
  have hi_g1n : Integrable g1n (P : Measure ℝ) := by
    have hsub : Integrable (fun x : ℝ => x ^ 2 + n4RefA P * x) (P : Measure ℝ) :=
      hP.integrable_sq.add (hP.integrable_id.const_mul _)
    have heq : g1n = Set.indicator Sneg (fun x : ℝ => x ^ 2 + n4RefA P * x) := by
      funext x; dsimp [g1n]; by_cases hm : x ∈ Sneg
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; ring
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
    rw [heq]; exact hsub.indicator hm_neg
  let RHS : ℝ → ℝ := fun x =>
    S * n4ExcessIntegrand P x + lam0 * g0 x + lamPos * g2p x + lamNeg * g2n x +
      thetaPos * g1p x + thetaNeg * g1n x
  have hi_RHS : Integrable RHS (P : Measure ℝ) :=
    (((((hP.integrable_n4ExcessIntegrand.const_mul S).add (hi_g0.const_mul lam0)).add
      (hi_g2p.const_mul lamPos)).add (hi_g2n.const_mul lamNeg)).add
      (hi_g1p.const_mul thetaPos)).add (hi_g1n.const_mul thetaNeg)
  have hae : ∀ᵐ x ∂(P : Measure ℝ), n4ExcessIntegrand P x * Φ x ≤ RHS x := by
    filter_upwards [hsupp] with x hxR
    dsimp only [RHS, g0, g2p, g2n, g1p, g1n]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · by_cases hxa : x = -n4RefA P
      · subst hxa
        have hW0 : n4ExcessIntegrand P (-n4RefA P) = 0 := by
          unfold n4ExcessIntegrand
          rw [max_eq_right (by linarith : -n4RefA P ≤ 0), neg_neg, max_eq_left ha_pos.le]
          ring
        have hne0 : -n4RefA P ∈ S0 := by change -n4RefA P ≠ 0; linarith
        have hn2p : -n4RefA P ∉ Spos := fun h => by linarith [h.1]
        have hn2n : -n4RefA P ∉ Sneg := fun h => h.2 rfl
        rw [hW0, zero_mul, mul_zero, Set.indicator_of_mem hne0,
          Set.indicator_of_notMem hn2p, Set.indicator_of_notMem hn2n,
          Set.indicator_of_notMem hn2p, Set.indicator_of_notMem hn2n]
        unfold n4ScaleC
        have hnp : ¬ 0 < -n4RefA P := by linarith
        have hlt : -n4RefA P < 0 := by linarith
        simp only [hnp, ↓reduceIte, hlt, abs_neg, abs_of_pos ha_pos, div_self ha_pos.ne', sub_self]
        norm_num
      · let y : ℝ := -x
        have hy_pos : 0 < y := neg_pos.mpr hx
        have hy_le : y ≤ Rstar := by dsimp [y]; rwa [abs_of_neg hx] at hxR
        have hy_ne : y ≠ n4RefA P := fun h => hxa (by dsimp [y] at h; linarith)
        have hbnd := hneg y hy_pos hy_le hy_ne
        have hny : -y = x := neg_neg x
        rw [hny] at hbnd
        have hW_eq : n4ExcessIntegrand P x = y * (y - n4RefA P) ^ 2 := by
          unfold n4ExcessIntegrand
          rw [max_eq_right hx.le, max_eq_left hy_pos.le]
          dsimp [y]; ring
        have hW_nn : 0 ≤ y * (y - n4RefA P) ^ 2 := mul_nonneg hy_pos.le (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_left hbnd hW_nn
        have hne0 : x ∈ S0 := hx.ne
        have hn2p : x ∉ Spos := fun h => by linarith [h.1]
        have hm2n : x ∈ Sneg := ⟨hx, hxa⟩
        rw [hW_eq, Set.indicator_of_mem hne0, Set.indicator_of_notMem hn2p,
          Set.indicator_of_mem hm2n, Set.indicator_of_notMem hn2p,
          Set.indicator_of_mem hm2n]
        unfold n4ScaleC
        have hnp : ¬ 0 < x := not_lt.mpr hx.le
        simp only [hnp, ↓reduceIte, hx, abs_of_neg hx]
        change y * (y - n4RefA P) ^ 2 * Φ x ≤
          S * (y * (y - n4RefA P) ^ 2) + lam0 * (1 - y / n4RefA P) ^ 2 +
            lamPos * 0 + lamNeg * y + thetaPos * 0 +
            thetaNeg * (y * (y - n4RefA P))
        have hsub_ne : y - n4RefA P ≠ 0 := sub_ne_zero.mpr hy_ne
        have hident :
            y * (y - n4RefA P) ^ 2 *
              (S + lam0 / (n4RefA P ^ 2 * y) + lamNeg / (y - n4RefA P) ^ 2 +
                thetaNeg / (y - n4RefA P)) =
            S * (y * (y - n4RefA P) ^ 2) + lam0 * (1 - y / n4RefA P) ^ 2 +
              lamPos * 0 + lamNeg * y + thetaPos * 0 +
              thetaNeg * (y * (y - n4RefA P)) := by
          field_simp [ha_pos.ne', hy_pos.ne', hsub_ne]
          ring
        linarith
    · have hn0 : (0 : ℝ) ∉ S0 := fun h => h rfl
      have hnp : (0 : ℝ) ∉ Spos := fun h => lt_irrefl 0 h.1
      have hnn : (0 : ℝ) ∉ Sneg := fun h => lt_irrefl 0 h.1
      rw [Set.indicator_of_notMem hn0, Set.indicator_of_notMem hnp,
        Set.indicator_of_notMem hnn, Set.indicator_of_notMem hnp,
        Set.indicator_of_notMem hnn]
      simp [n4ExcessIntegrand]
    · by_cases hxb : x = n4RefB P
      · subst hxb
        have hW0 : n4ExcessIntegrand P (n4RefB P) = 0 := by
          unfold n4ExcessIntegrand
          rw [max_eq_left hb_pos.le, max_eq_right (by linarith : -n4RefB P ≤ 0)]
          ring
        have hne0 : n4RefB P ∈ S0 := hb_pos.ne'
        have hn2p : n4RefB P ∉ Spos := fun h => h.2 rfl
        have hn2n : n4RefB P ∉ Sneg := fun h => by linarith [h.1]
        rw [hW0, zero_mul, mul_zero, Set.indicator_of_mem hne0,
          Set.indicator_of_notMem hn2p, Set.indicator_of_notMem hn2n,
          Set.indicator_of_notMem hn2p, Set.indicator_of_notMem hn2n]
        unfold n4ScaleC
        simp only [hb_pos, ↓reduceIte, abs_of_pos hb_pos, div_self hb_pos.ne', sub_self]
        norm_num
      · have hx_le : x ≤ Rstar := by rwa [abs_of_pos hx] at hxR
        have hbnd := hpos x hx hx_le hxb
        have hW_eq : n4ExcessIntegrand P x = x * (x - n4RefB P) ^ 2 := by
          unfold n4ExcessIntegrand
          rw [max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
          ring
        have hW_nn : 0 ≤ x * (x - n4RefB P) ^ 2 := mul_nonneg hx.le (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_left hbnd hW_nn
        have hne0 : x ∈ S0 := hx.ne'
        have hm2p : x ∈ Spos := ⟨hx, hxb⟩
        have hn2n : x ∉ Sneg := fun h => by linarith [h.1]
        rw [hW_eq, Set.indicator_of_mem hne0, Set.indicator_of_mem hm2p,
          Set.indicator_of_notMem hn2n, Set.indicator_of_mem hm2p,
          Set.indicator_of_notMem hn2n]
        unfold n4ScaleC
        simp only [hx, ↓reduceIte, abs_of_pos hx]
        have hsub_ne : x - n4RefB P ≠ 0 := sub_ne_zero.mpr hxb
        have hident :
            x * (x - n4RefB P) ^ 2 *
              (S + lam0 / (n4RefB P ^ 2 * x) + lamPos / (x - n4RefB P) ^ 2 +
                thetaPos / (x - n4RefB P)) =
            S * (x * (x - n4RefB P) ^ 2) + lam0 * (1 - x / n4RefB P) ^ 2 +
              lamPos * x + lamNeg * 0 + thetaPos * (x * (x - n4RefB P)) +
              thetaNeg * 0 := by
          field_simp [hb_pos.ne', hx.ne', hsub_ne]
          ring
        linarith
  have hint_le := integral_mono_ae hΦ_int hi_RHS hae
  have hRHS_val :
      (∫ x : ℝ, RHS x ∂(P : Measure ℝ)) ≤
        (1 - n4RefW P) * lam0 + halfAbsMean P * (lamPos + lamNeg) +
          S * (thirdAbsoluteMoment P - n4RefR P) := by
    dsimp [RHS]
    rw [integral_lin6_D hP.integrable_n4ExcessIntegrand hi_g0 hi_g2p hi_g2n hi_g1p hi_g1n,
      (integral_n4ExcessIntegrand_eq hP).1]
    have hg0_le : (∫ x : ℝ, g0 x ∂(P : Measure ℝ)) ≤ 1 - n4RefW P := by
      have hm_0 : MeasurableSet S0 := (measurableSet_singleton 0).compl
      dsimp only [g0]
      rw [integral_indicator hm_0]
      exact (integral_n4ResourceK0_eq hP).2
    have hg2p_le : (∫ x : ℝ, g2p x ∂(P : Measure ℝ)) ≤ halfAbsMean P := by
      dsimp [g2p, Spos]
      rw [integral_indicator hm_pos]
      exact (integral_n4ResourceK2_pos_eq hP).2
    have hg2n_le : (∫ x : ℝ, g2n x ∂(P : Measure ℝ)) ≤ halfAbsMean P := by
      dsimp [g2n, Sneg]
      rw [integral_indicator hm_neg]
      exact (integral_n4ResourceK2_neg_eq hP).2
    have hg1p_eq : (∫ x : ℝ, g1p x ∂(P : Measure ℝ)) = 0 := by
      dsimp [g1p, Spos]
      rw [integral_indicator hm_pos]
      exact integral_n4ResourceK1_pos_eq_zero hP
    have hg1n_eq : (∫ x : ℝ, g1n x ∂(P : Measure ℝ)) = 0 := by
      dsimp [g1n, Sneg]
      rw [integral_indicator hm_neg]
      exact integral_n4ResourceK1_neg_eq_zero hP
    rw [hg1p_eq, hg1n_eq, mul_zero, mul_zero, add_zero, add_zero]
    have hm0 := mul_le_mul_of_nonneg_left hg0_le hlam0
    have hmp := mul_le_mul_of_nonneg_left hg2p_le hlamPos
    have hmn := mul_le_mul_of_nonneg_left hg2n_le hlamNeg
    linarith
  exact hint_le.trans hRHS_val

/-- Signed linear frequency-response observable `A_H(σ, y) = Re ∑_{j ∈ L} 4 κ_j g(q_j)^3 r_{q_j}(σ, y)`
(`main.tex`, line 2427). -/
def n4SignedLinearResponse {ι : Type*} {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (L : Finset ι) (κ : ι → ℂ) (q : ι → ℝ) (σ c y : ℝ) : ℝ :=
  (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
    n4HermiteGenocchi (σ * q j) c y).re

/-- **Signed multi-frequency linear response pricing (`j:finite:n4priced`, `main.tex`, line 2443):**
if `|X| ≤ R_*` `P`-a.e. and `S_H` bounds the pointwise residual of `A_H(σ, y)` against
`λ_0 k_0 + λ_σ k_2 + θ_σ k_1` on `(0, R_*] \ {c_σ}` with `λ_0, λ_+, λ_- ≥ 0`, then
`Re ∑_{j ∈ L} 4 κ_j g(q_j)^3 (φ_P(q_j) - g(q_j)) ≤ (1 - w) λ_0 + u (λ_+ + λ_-) + S_H (ρ - r)`. -/
theorem re_sum_n4LinearResponse_le_priced {ι : Type*} {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {Rstar : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ Rstar)
    (L : Finset ι) (κ : ι → ℂ) (q : ι → ℝ)
    {lam0 lamPos lamNeg thetaPos thetaNeg SH : ℝ}
    (hlam0 : 0 ≤ lam0) (hlamPos : 0 ≤ lamPos) (hlamNeg : 0 ≤ lamNeg)
    (hpos : ∀ y : ℝ, 0 < y → y ≤ Rstar → y ≠ n4RefB P →
      n4SignedLinearResponse hP L κ q 1 (n4RefB P) y ≤
        SH + lam0 / (n4RefB P ^ 2 * y) +
          lamPos / (y - n4RefB P) ^ 2 + thetaPos / (y - n4RefB P))
    (hneg : ∀ y : ℝ, 0 < y → y ≤ Rstar → y ≠ n4RefA P →
      n4SignedLinearResponse hP L κ q (-1) (n4RefA P) y ≤
        SH + lam0 / (n4RefA P ^ 2 * y) +
          lamNeg / (y - n4RefA P) ^ 2 + thetaNeg / (y - n4RefA P)) :
    (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
        (marginalCharFun P (q j) - marginalCharFun (n4ReferenceLaw P hP) (q j))).re ≤
      (1 - n4RefW P) * lam0 + halfAbsMean P * (lamPos + lamNeg) +
        SH * (thirdAbsoluteMoment P - n4RefR P) := by
  let Φ : ℝ → ℝ := fun x =>
    (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
      n4HermiteKernel P (q j) x).re
  have hc_int : Integrable (fun x : ℝ =>
      ∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
        ((n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P (q j) x)) (P : Measure ℝ) :=
    integrable_finsetSum L fun j _ =>
      (hP.integrable_n4Excess_mul_hermiteKernel (q j)).const_mul _
  have hΦ_int : Integrable (fun x : ℝ => n4ExcessIntegrand P x * Φ x) (P : Measure ℝ) := by
    have hre_eq : (fun x : ℝ => n4ExcessIntegrand P x * Φ x) =
        fun x : ℝ => (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
          ((n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P (q j) x)).re := by
      funext x
      dsimp [Φ]
      have hmul : (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
          ((n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P (q j) x)) =
          (n4ExcessIntegrand P x : ℂ) *
            ∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
              n4HermiteKernel P (q j) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hmul, Complex.re_ofReal_mul]
    rw [hre_eq]
    exact Complex.reCLM.integrable_comp hc_int
  have hId :
      (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
        (marginalCharFun P (q j) - marginalCharFun (n4ReferenceLaw P hP) (q j))).re =
      ∫ x : ℝ, n4ExcessIntegrand P x * Φ x ∂(P : Measure ℝ) := by
    have hsum_int :
        (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
          (marginalCharFun P (q j) - marginalCharFun (n4ReferenceLaw P hP) (q j))) =
        ∫ x : ℝ, ∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
          ((n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P (q j) x) ∂(P : Measure ℝ) := by
      rw [integral_finsetSum L fun j _ =>
        (hP.integrable_n4Excess_mul_hermiteKernel (q j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, marginalCharFun_sub_n4ReferenceLaw_eq hP (q j)]
    rw [hsum_int]
    change Complex.reCLM _ = _
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
      ((n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P (q j) x)).re =
      n4ExcessIntegrand P x * Φ x
    dsimp [Φ]
    have hmul : (∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
        ((n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P (q j) x)) =
        (n4ExcessIntegrand P x : ℂ) *
          ∑ j ∈ L, 4 * κ j * marginalCharFun (n4ReferenceLaw P hP) (q j) ^ 3 *
            n4HermiteKernel P (q j) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hId]
  refine integral_n4Excess_mul_le_of_priced hP hsupp hΦ_int thetaPos thetaNeg
    hlam0 hlamPos hlamNeg ?_ ?_
  · intro y hy_pos hy_le hy_ne
    have heq : Φ y = n4SignedLinearResponse hP L κ q 1 (n4RefB P) y := by
      dsimp [Φ, n4SignedLinearResponse]
      unfold n4HermiteKernel realSign n4ScaleC
      simp [hy_pos, abs_of_pos hy_pos]
    rw [heq]
    exact hpos y hy_pos hy_le hy_ne
  · intro y hy_pos hy_le hy_ne
    have hneg_y : -y < 0 := neg_lt_zero.mpr hy_pos
    have hnp : ¬ 0 < -y := not_lt.mpr hneg_y.le
    have heq : Φ (-y) = n4SignedLinearResponse hP L κ q (-1) (n4RefA P) y := by
      dsimp [Φ, n4SignedLinearResponse]
      unfold n4HermiteKernel realSign n4ScaleC
      simp [hnp, hneg_y, abs_of_pos hy_pos]
    rw [heq]
    exact hneg y hy_pos hy_le hy_ne

/-- **Single-frequency modulus affine radius pricing (`main.tex`, lines 2573–2582):**
if `|X| ≤ R_*` `P`-a.e. and `‖r_q(σ, y)‖ ≤ S_j + λ_0 k_0 + λ_σ k_2 + θ_σ k_1` on `(0, R_*] \ {c_σ}`
with `λ_0, λ_+, λ_- ≥ 0`, then
`‖marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q‖ ≤ (1 - w) λ_0 + u (λ_+ + λ_-) + S_j (ρ - r)`. -/
theorem norm_marginalCharFun_sub_n4ReferenceLaw_le_priced {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {Rstar : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ Rstar)
    (q : ℝ) {lam0 lamPos lamNeg thetaPos thetaNeg Sj : ℝ}
    (hlam0 : 0 ≤ lam0) (hlamPos : 0 ≤ lamPos) (hlamNeg : 0 ≤ lamNeg)
    (hpos : ∀ y : ℝ, 0 < y → y ≤ Rstar → y ≠ n4RefB P →
      ‖n4HermiteGenocchi q (n4RefB P) y‖ ≤
        Sj + lam0 / (n4RefB P ^ 2 * y) +
          lamPos / (y - n4RefB P) ^ 2 + thetaPos / (y - n4RefB P))
    (hneg : ∀ y : ℝ, 0 < y → y ≤ Rstar → y ≠ n4RefA P →
      ‖n4HermiteGenocchi (-q) (n4RefA P) y‖ ≤
        Sj + lam0 / (n4RefA P ^ 2 * y) +
          lamNeg / (y - n4RefA P) ^ 2 + thetaNeg / (y - n4RefA P)) :
    ‖marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q‖ ≤
      (1 - n4RefW P) * lam0 + halfAbsMean P * (lamPos + lamNeg) +
        Sj * (thirdAbsoluteMoment P - n4RefR P) := by
  rw [marginalCharFun_sub_n4ReferenceLaw_eq hP q]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm_eq : (fun x : ℝ => ‖(n4ExcessIntegrand P x : ℂ) * n4HermiteKernel P q x‖) =
      fun x : ℝ => n4ExcessIntegrand P x * ‖n4HermiteKernel P q x‖ := by
    funext x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (n4ExcessIntegrand_nonneg P x)]
  rw [hnorm_eq]
  have hΦ_int : Integrable (fun x : ℝ => n4ExcessIntegrand P x * ‖n4HermiteKernel P q x‖)
      (P : Measure ℝ) := by
    rw [← hnorm_eq]
    exact (hP.integrable_n4Excess_mul_hermiteKernel q).norm
  refine integral_n4Excess_mul_le_of_priced hP hsupp hΦ_int thetaPos thetaNeg
    hlam0 hlamPos hlamNeg ?_ ?_
  · intro y hy_pos hy_le hy_ne
    unfold n4HermiteKernel realSign n4ScaleC
    simp only [hy_pos, ↓reduceIte, one_mul, abs_of_pos hy_pos]
    exact hpos y hy_pos hy_le hy_ne
  · intro y hy_pos hy_le hy_ne
    have hneg_y : -y < 0 := neg_lt_zero.mpr hy_pos
    have hnp : ¬ 0 < -y := not_lt.mpr hneg_y.le
    unfold n4HermiteKernel realSign n4ScaleC
    simp only [hnp, ↓reduceIte, hneg_y, neg_mul, one_mul, abs_neg, abs_of_pos hy_pos]
    exact hneg y hy_pos hy_le hy_ne

end BerryEsseen
