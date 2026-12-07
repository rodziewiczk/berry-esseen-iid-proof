module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two Corners of a Complex-Power Rectangle (`j:finite:two-corners`)

Formalizes Lemma `j:finite:two-corners` (`main.tex`, lines 2849–2868):
for `n ≥ 2`, `a ≥ 0`, `0 < x₀ ≤ x₁`, `Y ≥ 0`, if `(n - 2) Y ≤ (3 / 2) x₀` and
`(2 n - 1) x₀ ^ n ≥ (n - 1) a`, then for every `(x, y) ∈ [x₀, x₁] × [-Y, Y]`,
```
‖(x + y * I) ^ n - a‖ ^ 2 ≤ max (‖(x₀ + Y * I) ^ n - a‖ ^ 2) (‖(x₁ + Y * I) ^ n - a‖ ^ 2).
```
-/

@[expose] public section

noncomputable section

open Set

namespace BerryEsseen

/-! ## 1. Arctan Sector Bound and Nonnegativity of `Re ((x + i y) ^ m)` -/

/-- Elementary MVT bound `|arctan t| ≤ |t|` from `(arctan)'(u) = 1 / (1 + u^2) ≤ 1`. -/
theorem abs_arctan_le_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u - Real.arctan u) (1 - 1 / (1 + u ^ 2)) u :=
    fun u => (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
  have hmono : Monotone (fun u : ℝ => u - Real.arctan u) := by
    apply monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    intro u
    rw [(hd u).deriv]
    have hden : (1 : ℝ) ≤ 1 + u ^ 2 := by nlinarith
    have hdiv : 1 / (1 + u ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ hden (by positivity)
    linarith
  rcases le_total 0 t with ht | ht
  · have h0 : (0 : ℝ) - Real.arctan 0 ≤ t - Real.arctan t := hmono ht
    rw [Real.arctan_zero, sub_zero] at h0
    have hnn : 0 ≤ Real.arctan t := Real.arctan_nonneg.mpr ht
    rw [abs_of_nonneg hnn, abs_of_nonneg ht]
    linarith
  · have h0 : t - Real.arctan t ≤ (0 : ℝ) - Real.arctan 0 := hmono ht
    rw [Real.arctan_zero, sub_zero] at h0
    have hnp : Real.arctan t ≤ 0 := Real.arctan_le_zero.mpr ht
    rw [abs_of_nonpos hnp, abs_of_nonpos ht]
    linarith

/-- If `x > 0` and `m * |y| ≤ (3 / 2) * x`, then `Re ((x + i y) ^ m) ≥ 0`, because
`|arg(x + i y)| = |arctan(y / x)| ≤ |y| / x` gives `|m * arg(x + i y)| ≤ 3 / 2 < π / 2`. -/
theorem re_complex_pow_nonneg {x y : ℝ} (m : ℕ) (hx : 0 < x)
    (hy : (m : ℝ) * |y| ≤ (3 / 2 : ℝ) * x) :
    0 ≤ (((x : ℂ) + (y : ℂ) * Complex.I) ^ m).re := by
  let θ : ℝ := Real.arctan (y / x)
  have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos (y / x)
  let r : ℝ := x / Real.cos θ
  have hr_pos : 0 < r := div_pos hx hcos_pos
  have hrcos : r * Real.cos θ = x := div_mul_cancel₀ x hcos_pos.ne'
  have hrsin : r * Real.sin θ = y := by
    dsimp [r]
    have htan : Real.sin θ / Real.cos θ = y / x := by
      rw [← Real.tan_eq_sin_div_cos]
      exact Real.tan_arctan (y / x)
    calc
      x / Real.cos θ * Real.sin θ = x * (Real.sin θ / Real.cos θ) := by ring
      _ = x * (y / x) := by rw [htan]
      _ = y := mul_div_cancel₀ y hx.ne'
  have hz_polar : (x : ℂ) + (y : ℂ) * Complex.I = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    calc
      (x : ℂ) + (y : ℂ) * Complex.I
        = ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
            rw [hrcos, hrsin]
      _ = (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
            push_cast
            ring
  have hpow :
      ((x : ℂ) + (y : ℂ) * Complex.I) ^ m =
        ((r ^ m : ℝ) : ℂ) * Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hz_polar, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hre :
      (((x : ℂ) + (y : ℂ) * Complex.I) ^ m).re = r ^ m * Real.cos ((m : ℝ) * θ) := by
    rw [hpow, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  apply mul_nonneg (pow_nonneg hr_pos.le m)
  apply Real.cos_nonneg_of_mem_Icc
  have habs_theta : |θ| ≤ |y| / x := by
    calc
      |θ| ≤ |y / x| := abs_arctan_le_abs (y / x)
      _ = |y| / x := by rw [abs_div, abs_of_pos hx]
  have habs_mtheta : |(m : ℝ) * θ| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have hm1 : (m : ℝ) * |θ| ≤ (m : ℝ) * (|y| / x) :=
      mul_le_mul_of_nonneg_left habs_theta (Nat.cast_nonneg m)
    have hm2 : (m : ℝ) * (|y| / x) ≤ 3 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hx]
      linarith
    exact hm1.trans hm2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [abs_le] at habs_mtheta
  exact ⟨by linarith, by linarith⟩

/-! ## 2. Real/Imaginary Power Recurrences and Coordinatewise Derivatives -/

private def cpRe (k : ℕ) (x y : ℝ) : ℝ :=
  (((x : ℂ) + (y : ℂ) * Complex.I) ^ k).re

private def cpIm (k : ℕ) (x y : ℝ) : ℝ :=
  (((x : ℂ) + (y : ℂ) * Complex.I) ^ k).im

private theorem cpRe_zero (x y : ℝ) : cpRe 0 x y = 1 := by
  simp [cpRe]

private theorem cpIm_zero (x y : ℝ) : cpIm 0 x y = 0 := by
  simp [cpIm]

private theorem cpRe_succ (k : ℕ) (x y : ℝ) :
    cpRe (k + 1) x y = cpRe k x y * x - cpIm k x y * y := by
  unfold cpRe cpIm
  rw [pow_succ]
  simp [Complex.mul_re]

private theorem cpIm_succ (k : ℕ) (x y : ℝ) :
    cpIm (k + 1) x y = cpRe k x y * y + cpIm k x y * x := by
  unfold cpRe cpIm
  rw [pow_succ]
  simp [Complex.mul_im]

private theorem cpRe_im_neg_y (k : ℕ) (x y : ℝ) :
    cpRe k x (-y) = cpRe k x y ∧ cpIm k x (-y) = -cpIm k x y := by
  induction k with
  | zero => simp [cpRe_zero, cpIm_zero]
  | succ k ih =>
    rw [cpRe_succ, cpRe_succ, cpIm_succ, cpIm_succ, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

private theorem cpRe_sq_add_cpIm_sq (k : ℕ) (x y : ℝ) :
    cpRe k x y ^ 2 + cpIm k x y ^ 2 = (x ^ 2 + y ^ 2) ^ k := by
  induction k with
  | zero => simp [cpRe_zero, cpIm_zero]
  | succ k ih =>
    rw [cpRe_succ, cpIm_succ, pow_succ (x ^ 2 + y ^ 2) k, ← ih]
    ring

private theorem hasDerivAt_cp_x (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => cpRe (k + 1) t y) ((k + 1 : ℝ) * cpRe k x y) x ∧
    HasDerivAt (fun t : ℝ => cpIm (k + 1) t y) ((k + 1 : ℝ) * cpIm k x y) x := by
  induction k with
  | zero =>
    have hre_eq : (fun t : ℝ => cpRe 1 t y) = fun t : ℝ => t := by
      funext t; simp [cpRe_succ, cpRe_zero, cpIm_zero]
    have him_eq : (fun t : ℝ => cpIm 1 t y) = fun _ : ℝ => y := by
      funext t; simp [cpIm_succ, cpRe_zero, cpIm_zero]
    rw [hre_eq, him_eq, cpRe_zero, cpIm_zero]
    refine ⟨?_, ?_⟩
    · simpa using hasDerivAt_id' x
    · simpa using hasDerivAt_const x y
  | succ k ih =>
    have hre_eq : (fun t : ℝ => cpRe (k + 2) t y) =
        fun t : ℝ => cpRe (k + 1) t y * t - cpIm (k + 1) t y * y := by
      funext t; exact cpRe_succ (k + 1) t y
    have him_eq : (fun t : ℝ => cpIm (k + 2) t y) =
        fun t : ℝ => cpRe (k + 1) t y * y + cpIm (k + 1) t y * t := by
      funext t; exact cpIm_succ (k + 1) t y
    rw [hre_eq, him_eq]
    refine ⟨?_, ?_⟩
    · have hd := (ih.1.mul (hasDerivAt_id' x)).sub (ih.2.mul_const y)
      refine hd.congr_deriv ?_
      rw [cpRe_succ]
      push_cast
      ring
    · have hd := (ih.1.mul_const y).add (ih.2.mul (hasDerivAt_id' x))
      refine hd.congr_deriv ?_
      rw [cpIm_succ]
      push_cast
      ring

private theorem hasDerivAt_cp_y (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => cpRe (k + 1) x t) (-(k + 1 : ℝ) * cpIm k x y) y ∧
    HasDerivAt (fun t : ℝ => cpIm (k + 1) x t) ((k + 1 : ℝ) * cpRe k x y) y := by
  induction k with
  | zero =>
    have hre_eq : (fun t : ℝ => cpRe 1 x t) = fun _ : ℝ => x := by
      funext t; simp [cpRe_succ, cpRe_zero, cpIm_zero]
    have him_eq : (fun t : ℝ => cpIm 1 x t) = fun t : ℝ => t := by
      funext t; simp [cpIm_succ, cpRe_zero, cpIm_zero]
    rw [hre_eq, him_eq, cpRe_zero, cpIm_zero]
    refine ⟨?_, ?_⟩
    · simpa using hasDerivAt_const y x
    · simpa using hasDerivAt_id' y
  | succ k ih =>
    have hre_eq : (fun t : ℝ => cpRe (k + 2) x t) =
        fun t : ℝ => cpRe (k + 1) x t * x - cpIm (k + 1) x t * t := by
      funext t; exact cpRe_succ (k + 1) x t
    have him_eq : (fun t : ℝ => cpIm (k + 2) x t) =
        fun t : ℝ => cpRe (k + 1) x t * t + cpIm (k + 1) x t * x := by
      funext t; exact cpIm_succ (k + 1) x t
    rw [hre_eq, him_eq]
    refine ⟨?_, ?_⟩
    · have hd := (ih.1.mul_const x).sub (ih.2.mul (hasDerivAt_id y))
      refine hd.congr_deriv ?_
      dsimp only [id]
      rw [cpIm_succ]
      push_cast
      ring
    · have hd := (ih.1.mul (hasDerivAt_id y)).add (ih.2.mul_const x)
      refine hd.congr_deriv ?_
      dsimp only [id]
      rw [cpRe_succ]
      push_cast
      ring

private theorem le_max_of_deriv2_nonneg {f f₁ f₂ : ℝ → ℝ} {a b t : ℝ}
    (hf₁ : ∀ s : ℝ, HasDerivAt f (f₁ s) s)
    (hf₂ : ∀ s : ℝ, HasDerivAt f₁ (f₂ s) s)
    (hf₂_nn : ∀ s ∈ Icc a b, 0 ≤ f₂ s)
    (ht : t ∈ Icc a b) :
    f t ≤ max (f a) (f b) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun s => (hf₁ s).continuousAt
  have hf₁_cont : Continuous f₁ :=
    continuous_iff_continuousAt.mpr fun s => (hf₂ s).continuousAt
  have hf₁_mono : MonotoneOn f₁ (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf₁_cont.continuousOn
    · exact fun s _ => (hf₂ s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hf₂ s).deriv]
      exact hf₂_nn s (interior_subset hs)
  by_cases hsign : f₁ t ≤ 0
  · have hanti : AntitoneOn f (Icc a t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a t) hf_cont.continuousOn
      · exact fun s _ => (hf₁ s).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs_at : s ∈ Icc a t := interior_subset hs
        have hs_ab : s ∈ Icc a b := ⟨hs_at.1, hs_at.2.trans ht.2⟩
        rw [(hf₁ s).deriv]
        exact (hf₁_mono hs_ab ht hs_at.2).trans hsign
    exact (hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1).trans (le_max_left _ _)
  · have hpos : 0 < f₁ t := lt_of_not_ge hsign
    have hmono : MonotoneOn f (Icc t b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t b) hf_cont.continuousOn
      · exact fun s _ => (hf₁ s).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs_tb : s ∈ Icc t b := interior_subset hs
        have hs_ab : s ∈ Icc a b := ⟨ht.1.trans hs_tb.1, hs_tb.2⟩
        rw [(hf₁ s).deriv]
        exact hpos.le.trans (hf₁_mono ht hs_ab hs_tb.1)
    exact (hmono ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2).trans (le_max_right _ _)

/-! ## 3. Lemma `j:finite:two-corners` -/

private def cpObj (n : ℕ) (a x y : ℝ) : ℝ :=
  (cpRe n x y - a) ^ 2 + cpIm n x y ^ 2

private theorem norm_sq_complex_pow_sub_eq_cpObj (n : ℕ) (a x y : ℝ) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ n - (a : ℂ)‖ ^ 2 = cpObj n a x y := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold cpObj cpRe cpIm
  simp [sq]

/-- **Lemma `j:finite:two-corners` (Two corners of a complex-power rectangle)**
(`main.tex`, lines 2849–2868).
Let `n ≥ 2`, `a ≥ 0`, `0 < x₀ ≤ x₁`, and `Y ≥ 0`. If `(n - 2) Y ≤ (3 / 2) x₀` and
`(2 n - 1) x₀ ^ n ≥ (n - 1) a`, then for all `(x, y) ∈ [x₀, x₁] × [-Y, Y]`,
`‖(x + i y) ^ n - a‖ ^ 2 ≤ max (‖(x₀ + i Y) ^ n - a‖ ^ 2) (‖(x₁ + i Y) ^ n - a‖ ^ 2)`. -/
theorem norm_sq_complex_pow_sub_le_max_two_corners
    (n : ℕ) (hn : 2 ≤ n) {a x0 x1 Y x y : ℝ}
    (ha : 0 ≤ a) (hx0 : 0 < x0) (hY : 0 ≤ Y)
    (harg : ((n - 2 : ℕ) : ℝ) * Y ≤ (3 / 2 : ℝ) * x0)
    (hcurv : ((n - 1 : ℕ) : ℝ) * a ≤ ((2 * n - 1 : ℕ) : ℝ) * x0 ^ n)
    (hx : x ∈ Icc x0 x1) (hy : y ∈ Icc (-Y) Y) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ n - (a : ℂ)‖ ^ 2 ≤
      max (‖((x0 : ℂ) + (Y : ℂ) * Complex.I) ^ n - (a : ℂ)‖ ^ 2)
        (‖((x1 : ℂ) + (Y : ℂ) * Complex.I) ^ n - (a : ℂ)‖ ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [norm_sq_complex_pow_sub_eq_cpObj]
  have hm_sub : (m + 2 - 2 : ℕ) = m := by omega
  have hn1_sub : (m + 2 - 1 : ℕ) = m + 1 := by omega
  have h2n1_sub : (2 * (m + 2) - 1 : ℕ) = 2 * m + 3 := by omega
  rw [hm_sub] at harg
  rw [hn1_sub, h2n1_sub] at hcurv
  -- Step 1: Fix `x ∈ [x0, x1]` and maximize `t ↦ cpObj (m + 2) a x t` over `[-Y, Y]`.
  let fy1 : ℝ → ℝ := fun t =>
    2 * (m + 2 : ℝ) * (t * (cpRe (m + 1) x t ^ 2 + cpIm (m + 1) x t ^ 2) + a * cpIm (m + 1) x t)
  let fy2 : ℝ → ℝ := fun t =>
    2 * (m + 2 : ℝ) *
      ((cpRe (m + 1) x t ^ 2 + cpIm (m + 1) x t ^ 2) +
        2 * (m + 1 : ℝ) * t ^ 2 * (cpRe m x t ^ 2 + cpIm m x t ^ 2) +
        (m + 1 : ℝ) * a * cpRe m x t)
  have hfy1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => cpObj (m + 2) a x s) (fy1 t) t := by
    intro t
    unfold cpObj
    have hd := hasDerivAt_cp_y (m + 1) x t
    have h1 := ((hd.1.sub_const a).pow 2).add (hd.2.pow 2)
    refine h1.congr_deriv ?_
    dsimp [fy1]
    rw [cpRe_succ (m + 1) x t, cpIm_succ (m + 1) x t]
    push_cast
    ring
  have hfy2 : ∀ t : ℝ, HasDerivAt fy1 (fy2 t) t := by
    intro t
    dsimp [fy1]
    have hd := hasDerivAt_cp_y m x t
    have hnorm := (hd.1.pow 2).add (hd.2.pow 2)
    have hprod := (hasDerivAt_id t).mul hnorm
    have hlin := hd.2.const_mul a
    have htot := (hprod.add hlin).const_mul (2 * (m + 2 : ℝ))
    refine htot.congr_deriv ?_
    dsimp [fy2, id]
    rw [cpRe_succ m x t, cpIm_succ m x t]
    ring
  have hfy2_nn : ∀ t ∈ Icc (-Y) Y, 0 ≤ fy2 t := by
    intro t ht
    have hx_pos : 0 < x := lt_of_lt_of_le hx0 hx.1
    have ht_abs : |t| ≤ Y := abs_le.mpr ht
    have hsec : (m : ℝ) * |t| ≤ (3 / 2 : ℝ) * x := by
      calc
        (m : ℝ) * |t| ≤ (m : ℝ) * Y :=
          mul_le_mul_of_nonneg_left ht_abs (Nat.cast_nonneg m)
        _ ≤ (3 / 2 : ℝ) * x0 := harg
        _ ≤ (3 / 2 : ℝ) * x := by linarith [hx.1]
    have hre_nn : 0 ≤ cpRe m x t := re_complex_pow_nonneg m hx_pos hsec
    dsimp [fy2]
    have hterm1 : 0 ≤ cpRe (m + 1) x t ^ 2 + cpIm (m + 1) x t ^ 2 := by positivity
    have hterm2 : 0 ≤ 2 * (m + 1 : ℝ) * t ^ 2 * (cpRe m x t ^ 2 + cpIm m x t ^ 2) := by positivity
    have hterm3 : 0 ≤ (m + 1 : ℝ) * a * cpRe m x t :=
      mul_nonneg (mul_nonneg (by positivity) ha) hre_nn
    have hc : 0 ≤ 2 * (m + 2 : ℝ) := by positivity
    exact mul_nonneg hc (by linarith)
  have hy_step := le_max_of_deriv2_nonneg hfy1 hfy2 hfy2_nn hy
  have hsymm : cpObj (m + 2) a x (-Y) = cpObj (m + 2) a x Y := by
    unfold cpObj
    have h := cpRe_im_neg_y (m + 2) x Y
    rw [h.1, h.2]
    ring
  rw [hsymm, max_self] at hy_step
  -- Step 2: Maximize `s ↦ cpObj (m + 2) a s Y` over `[x0, x1]`.
  let fx1 : ℝ → ℝ := fun s =>
    2 * (m + 2 : ℝ) * (s * (cpRe (m + 1) s Y ^ 2 + cpIm (m + 1) s Y ^ 2) - a * cpRe (m + 1) s Y)
  let fx2 : ℝ → ℝ := fun s =>
    2 * (m + 2 : ℝ) *
      ((cpRe (m + 1) s Y ^ 2 + cpIm (m + 1) s Y ^ 2) +
        2 * (m + 1 : ℝ) * s ^ 2 * (cpRe m s Y ^ 2 + cpIm m s Y ^ 2) -
        (m + 1 : ℝ) * a * cpRe m s Y)
  have hfx1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => cpObj (m + 2) a u Y) (fx1 s) s := by
    intro s
    unfold cpObj
    have hd := hasDerivAt_cp_x (m + 1) s Y
    have h1 := ((hd.1.sub_const a).pow 2).add (hd.2.pow 2)
    refine h1.congr_deriv ?_
    dsimp [fx1]
    rw [cpRe_succ (m + 1) s Y, cpIm_succ (m + 1) s Y]
    push_cast
    ring
  have hfx2 : ∀ s : ℝ, HasDerivAt fx1 (fx2 s) s := by
    intro s
    dsimp [fx1]
    have hd := hasDerivAt_cp_x m s Y
    have hnorm := (hd.1.pow 2).add (hd.2.pow 2)
    have hprod := (hasDerivAt_id s).mul hnorm
    have hlin := hd.1.const_mul a
    have htot := (hprod.sub hlin).const_mul (2 * (m + 2 : ℝ))
    refine htot.congr_deriv ?_
    dsimp [fx2, id]
    rw [cpRe_succ m s Y, cpIm_succ m s Y]
    ring
  have hfx2_nn : ∀ s ∈ Icc x0 x1, 0 ≤ fx2 s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hx0 hs.1
    have hsec : (m : ℝ) * |Y| ≤ (3 / 2 : ℝ) * s := by
      rw [abs_of_nonneg hY]
      calc
        (m : ℝ) * Y ≤ (3 / 2 : ℝ) * x0 := harg
        _ ≤ (3 / 2 : ℝ) * s := by linarith [hs.1]
    have hre_nn : 0 ≤ cpRe m s Y := re_complex_pow_nonneg m hs_pos hsec
    dsimp [fx2]
    apply mul_nonneg (by positivity)
    -- Show `B ≤ A` via `B ^ 2 ≤ A ^ 2` with `A ≥ 0`, `B ≥ 0` (pure polynomial comparison).
    set Rm2 : ℝ := cpRe m s Y ^ 2 + cpIm m s Y ^ 2
    have hRm2_eq : Rm2 = (s ^ 2 + Y ^ 2) ^ m := cpRe_sq_add_cpIm_sq m s Y
    have hRm1_eq : cpRe (m + 1) s Y ^ 2 + cpIm (m + 1) s Y ^ 2 = (s ^ 2 + Y ^ 2) * Rm2 := by
      rw [cpRe_sq_add_cpIm_sq (m + 1) s Y, pow_succ', ← hRm2_eq]
    rw [hRm1_eq]
    have hA_eq :
        (s ^ 2 + Y ^ 2) * Rm2 + 2 * (m + 1 : ℝ) * s ^ 2 * Rm2 =
          ((2 * (m : ℝ) + 3) * s ^ 2 + Y ^ 2) * Rm2 := by ring
    rw [hA_eq]
    set A : ℝ := ((2 * (m : ℝ) + 3) * s ^ 2 + Y ^ 2) * Rm2
    set B : ℝ := (m + 1 : ℝ) * a * cpRe m s Y
    have hRm2_nn : 0 ≤ Rm2 := by dsimp [Rm2]; positivity
    have hA_nn : 0 ≤ A := mul_nonneg (by positivity) hRm2_nn
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) ha) hre_nn
    have hcurv' : (m + 1 : ℝ) * a ≤ (2 * (m : ℝ) + 3) * x0 ^ (m + 2) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hcurv
    have hx0_sq_le : x0 ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ hx0.le hs.1 2
    have hx0_2m_le : (x0 ^ 2) ^ m ≤ Rm2 := by
      rw [hRm2_eq]
      exact pow_le_pow_left₀ (sq_nonneg x0) (by nlinarith) m
    have hre_sq_le : cpRe m s Y ^ 2 ≤ Rm2 := by
      dsimp [Rm2]; nlinarith [sq_nonneg (cpIm m s Y)]
    have hfactor_le : (2 * (m : ℝ) + 3) * x0 ^ 2 ≤ (2 * (m : ℝ) + 3) * s ^ 2 + Y ^ 2 := by
      have hc : 0 ≤ 2 * (m : ℝ) + 3 := by positivity
      have hm1 := mul_le_mul_of_nonneg_left hx0_sq_le hc
      nlinarith [sq_nonneg Y]
    have hB2_le_A2 : B ^ 2 ≤ A ^ 2 := by
      have h1 : ((m + 1 : ℝ) * a) ^ 2 ≤ ((2 * (m : ℝ) + 3) * x0 ^ (m + 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcurv' 2
      have hpow_split :
          ((2 * (m : ℝ) + 3) * x0 ^ (m + 2)) ^ 2 =
            ((2 * (m : ℝ) + 3) * x0 ^ 2) ^ 2 * (x0 ^ 2) ^ m := by
        rw [show x0 ^ (m + 2) = x0 ^ m * x0 ^ 2 by ring]
        calc
          ((2 * (m : ℝ) + 3) * (x0 ^ m * x0 ^ 2)) ^ 2
            = ((2 * (m : ℝ) + 3) * x0 ^ 2) ^ 2 * (x0 ^ m) ^ 2 := by ring
          _ = ((2 * (m : ℝ) + 3) * x0 ^ 2) ^ 2 * (x0 ^ 2) ^ m := by
            rw [← pow_mul, mul_comm m 2, pow_mul]
      have h2 :
          ((2 * (m : ℝ) + 3) * x0 ^ 2) ^ 2 ≤ ((2 * (m : ℝ) + 3) * s ^ 2 + Y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfactor_le 2
      calc
        B ^ 2 = ((m + 1 : ℝ) * a) ^ 2 * cpRe m s Y ^ 2 := by dsimp [B]; ring
        _ ≤ ((2 * (m : ℝ) + 3) * x0 ^ (m + 2)) ^ 2 * Rm2 :=
          mul_le_mul h1 hre_sq_le (sq_nonneg _) (sq_nonneg _)
        _ = ((2 * (m : ℝ) + 3) * x0 ^ 2) ^ 2 * (x0 ^ 2) ^ m * Rm2 := by rw [hpow_split]
        _ ≤ ((2 * (m : ℝ) + 3) * s ^ 2 + Y ^ 2) ^ 2 * Rm2 * Rm2 := by
          have hm12 := mul_le_mul h2 hx0_2m_le (by positivity) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hm12 hRm2_nn
        _ = A ^ 2 := by dsimp [A]; ring
    have hBA : B ≤ A := by nlinarith
    linarith
  have hx_step := le_max_of_deriv2_nonneg hfx1 hfx2 hfx2_nn hx
  exact hy_step.trans hx_step

end BerryEsseen

end
