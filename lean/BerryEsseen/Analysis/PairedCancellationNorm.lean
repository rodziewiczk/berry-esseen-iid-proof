module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import BerryEsseen.Analysis.PearsonAndPairedRectangle

/-!
# Paired Cancellation Norm (`j:local:entry189:mills`), Four-Corner Feedback (`j:local:entry:corners`), and Floor-Transfer Exports (`j:local:transfer`)

This file formalizes the analytic core of paired Fourier cancellation, sign-aware
four-corner feedback, the conservation sign-license consequences, and the three
floor-transfer exports in Section 3 of the manuscript:

1. **Lemma `j:local:entry189:mills` (`sections/acquisition.tex`, lines 817–871):**
   for `I = √(π / 2)` and `J(z, c) = ∫_{0}^{∞} e^{-x^2/2} |z x^2 - c x^4| dx`,
   - integrability, nonnegativity, simultaneous-reflection invariance `J(-z, -c) = J(z, c)`,
     convexity on `ℝ × ℝ`, and the four-corner maximum bound on `[z_l, z_u] × [c_l, c_u]`;
   - exact opposite-sign formula `J(z, c) = √(π / 2) * (|z| + 3 * |c|)` whenever `z * c ≤ 0`;
   - exact positive-quadrant decomposition (`z, c > 0`, `r = √(z / c)`):
     `J(z, c) = √(π / 2) * (z - 3 * c) + 6 * c * r * e^{-r^2/2} + 2 * (3 * c - z) * ∫_{r}^{∞} e^{-t^2/2} dt`;
   - finite tail bound `J(z, c) ≤ U(z, c)`;
   - truncated continued-fraction Mills-ratio bounds (`Odd k` lower bound, `Even k` upper bound)
     proved by integration-by-parts moment recurrence without infinite-fraction convergence,
     yielding `J(z, c) ≤ V(z, c)` (`k = 11` for `x = z / c ≥ 3`, `k = 12` for `x < 3`),
     positivity `4 < 6 + 2 * (3 - x) / x * m_k(x)`, outward constant enclosures via `C10`,
     and the end-to-end corollary on `StandardizedLaw P` via Proposition `j:local:paired-rectangle`.

2. **Paired LOW floor monotonicity (`j:local:fourier:paired`, `sections/acquisition.tex`, lines 878–890)**
   and **Fourier remainder linear cap (`j:local:entry:remainder`, lines 533–536, via `C66`)**.

3. **Sign-aware phase curvature (`j:local:re:sign-aware-price`), Lemma `j:local:entry:corners`
   (`j:local:entry:four-corners`, `j:local:entry:feedback-values`), and Corollary `j:core:license`
   (`j:core:phase-price`, via `C7`, `C8`, `C39`)**.

4. **Theorem `j:local:transfer`(i)–(iii) scalar exports (`sections/acquisition.tex`, lines 627–660):**
   threshold cap, joint resource plane under the weighted invariant `n D ≤ N d`,
   and variance contraction across `n ≥ N`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace BerryEsseen

/-! ## Half-line Gaussian moment infrastructure -/

/-- Derivative of `y ↦ exp(-(y^2 / 2))`. -/
theorem hasDerivAt_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) (-x * Real.exp (-(x ^ 2 / 2))) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
    · funext y; simp [sq]
    · ring
  have hinner : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    convert (hsq.div_const (2 : ℝ)).neg using 1
    ring
  convert hinner.exp using 1
  ring

/-- Polynomial-Gaussian integrability on `(r, ∞)` for any `r ≥ 0` and degree `n : ℕ`. -/
theorem integrableOn_pow_mul_exp_neg_sq_div_two (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2 / 2))) (Set.Ioi r) := by
  have h0 : IntegrableOn
      (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < (n : ℝ))
  have hcongr : IntegrableOn
      (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2 / 2))) (Set.Ioi (0 : ℝ)) := by
    refine h0.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]
    congr 2
    ring
  exact hcongr.mono_set (Set.Ioi_subset_Ioi hr)

/-- Integrability of `exp(-(x^2 / 2))` on `(r, ∞)` for `r ≥ 0`. -/
theorem integrableOn_exp_neg_sq_div_two {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) (Set.Ioi r) := by
  simpa using integrableOn_pow_mul_exp_neg_sq_div_two 0 hr

/-- Exact half-line Gaussian integral `∫_{0}^{∞} e^{-x^2/2} dx = √(π / 2)`. -/
theorem integral_Ioi_zero_exp_neg_sq_div_two :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2))) = Real.sqrt (Real.pi / 2) := by
  have hg := integral_gaussian_Ioi (1 / 2 : ℝ)
  have hlhs :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2))) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    congr 1; ring
  rw [hlhs, hg]
  have hsq : (Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2) ^ 2 = Real.sqrt (Real.pi / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have h1 : 0 ≤ Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2 := by positivity
  have h2 : 0 ≤ Real.sqrt (Real.pi / 2) := by positivity
  nlinarith

/-- Tail identity `∫_{r}^{∞} (x^2 - 1) e^{-x^2/2} dx = r e^{-r^2/2}` for `r ≥ 0`. -/
theorem integral_Ioi_sq_sub_one_mul_exp {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Set.Ioi r, (x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) =
      r * Real.exp (-(r ^ 2 / 2)) := by
  let F : ℝ → ℝ := fun x => -x * Real.exp (-(x ^ 2 / 2))
  let F' : ℝ → ℝ := fun x => (x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := by
      convert (hasDerivAt_id' x).const_mul (-1 : ℝ) using 1
      · funext y; ring
      · ring
    convert h1.mul (hasDerivAt_exp_neg_sq_div_two x) using 1
    dsimp [F']
    ring
  have hF_int : IntegrableOn F (Set.Ioi r) := by
    have h1 := (integrableOn_pow_mul_exp_neg_sq_div_two 1 hr).neg
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp [F]; ring
  have hF'_int : IntegrableOn F' (Set.Ioi r) := by
    have h2 := integrableOn_pow_mul_exp_neg_sq_div_two 2 hr
    have h0 := integrableOn_exp_neg_sq_div_two hr
    refine (h2.sub h0).congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp [F']; ring
  have htend : Tendsto F atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hderiv x) hF'_int hF_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hF'_int htend
  simpa [F, F'] using hftc

/-- Second half-line Gaussian moment `∫_{0}^{∞} x^2 e^{-x^2/2} dx = √(π / 2)`. -/
theorem integral_Ioi_zero_sq_mul_exp :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(x ^ 2 / 2))) = Real.sqrt (Real.pi / 2) := by
  have htail := integral_Ioi_sq_sub_one_mul_exp (le_refl (0 : ℝ))
  simp only [zero_mul] at htail
  have h2 := integrableOn_pow_mul_exp_neg_sq_div_two 2 (le_refl (0 : ℝ))
  have h0 := integrableOn_exp_neg_sq_div_two (le_refl (0 : ℝ))
  have hsub :
      (∫ x in Set.Ioi (0 : ℝ), (x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) =
        (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(x ^ 2 / 2))) -
          (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2))) := by
    have heq :
        (fun x : ℝ => (x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) =
          fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2 / 2)) - Real.exp (-(x ^ 2 / 2)) := by
      funext x; ring
    rw [heq, integral_sub h2 h0]
  rw [hsub, integral_Ioi_zero_exp_neg_sq_div_two] at htail
  linarith

/-- Tail identity `∫_{r}^{∞} (x^4 - 3) e^{-x^2/2} dx = (r^3 + 3 r) e^{-r^2/2}` for `r ≥ 0`. -/
theorem integral_Ioi_pow4_sub_three_mul_exp {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Set.Ioi r, (x ^ 4 - 3) * Real.exp (-(x ^ 2 / 2))) =
      (r ^ 3 + 3 * r) * Real.exp (-(r ^ 2 / 2)) := by
  let F : ℝ → ℝ := fun x => -(x ^ 3 + 3 * x) * Real.exp (-(x ^ 2 / 2))
  let F' : ℝ → ℝ := fun x => (x ^ 4 - 3) * Real.exp (-(x ^ 2 / 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
      · funext y; simp [sq]
      · ring
    have hcube : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      convert hsq.mul (hasDerivAt_id' x) using 1
      · funext y; simp [pow_succ]
      · ring
    have hlin : HasDerivAt (fun y : ℝ => 3 * y) (3 * 1) x :=
      (hasDerivAt_id' x).const_mul (3 : ℝ)
    have hpoly : HasDerivAt (fun y : ℝ => -(y ^ 3 + 3 * y)) (-(3 * x ^ 2 + 3 * 1)) x :=
      (hcube.add hlin).neg
    convert hpoly.mul (hasDerivAt_exp_neg_sq_div_two x) using 1
    dsimp [F']
    ring
  have hF_int : IntegrableOn F (Set.Ioi r) := by
    have h3 := integrableOn_pow_mul_exp_neg_sq_div_two 3 hr
    have h1 := (integrableOn_pow_mul_exp_neg_sq_div_two 1 hr).const_mul 3
    refine (h3.add h1).neg.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp [F]; ring
  have hF'_int : IntegrableOn F' (Set.Ioi r) := by
    have h4 := integrableOn_pow_mul_exp_neg_sq_div_two 4 hr
    have h0 := (integrableOn_exp_neg_sq_div_two hr).const_mul 3
    refine (h4.sub h0).congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp [F']; ring
  have htend : Tendsto F atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hderiv x) hF'_int hF_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hF'_int htend
  change (∫ x in Set.Ioi r, F' x) = (r ^ 3 + 3 * r) * Real.exp (-(r ^ 2 / 2))
  rw [hftc]
  dsimp [F]
  ring

/-- Fourth half-line Gaussian moment `∫_{0}^{∞} x^4 e^{-x^2/2} dx = 3 √(π / 2)`. -/
theorem integral_Ioi_zero_pow4_mul_exp :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-(x ^ 2 / 2))) =
      3 * Real.sqrt (Real.pi / 2) := by
  have htail := integral_Ioi_pow4_sub_three_mul_exp (le_refl (0 : ℝ))
  have h0_rhs : ((0 : ℝ) ^ 3 + 3 * 0) * Real.exp (-((0 : ℝ) ^ 2 / 2)) = 0 := by ring
  rw [h0_rhs] at htail
  have h4 := integrableOn_pow_mul_exp_neg_sq_div_two 4 (le_refl (0 : ℝ))
  have h0 := (integrableOn_exp_neg_sq_div_two (le_refl (0 : ℝ))).const_mul 3
  have hsub :
      (∫ x in Set.Ioi (0 : ℝ), (x ^ 4 - 3) * Real.exp (-(x ^ 2 / 2))) =
        (∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-(x ^ 2 / 2))) -
          3 * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2))) := by
    have heq :
        (fun x : ℝ => (x ^ 4 - 3) * Real.exp (-(x ^ 2 / 2))) =
          fun x : ℝ => x ^ 4 * Real.exp (-(x ^ 2 / 2)) - 3 * Real.exp (-(x ^ 2 / 2)) := by
      funext x; ring
    rw [heq, integral_sub h4 h0, integral_const_mul]
  rw [hsub, integral_Ioi_zero_exp_neg_sq_div_two] at htail
  linarith

/-! ## Lemma `j:local:entry189:mills`: Definition, convexity, reflection, and `z c ≤ 0` -/

/-- Paired Fourier cancellation norm `J(z, c) = ∫_{0}^{∞} e^{-x^2/2} |z x^2 - c x^4| dx`
(`sections/acquisition.tex`, line 821). -/
def pairedCancelNorm (z c : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2)) * |z * x ^ 2 - c * x ^ 4|

/-- Integrability of the cancellation integrand on `(0, ∞)` for every `(z, c) ∈ ℝ^2`. -/
theorem integrableOn_pairedCancelIntegrand (z c : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 2 / 2)) * |z * x ^ 2 - c * x ^ 4|)
      (Set.Ioi (0 : ℝ)) := by
  have h2 := (integrableOn_pow_mul_exp_neg_sq_div_two 2 (le_refl (0 : ℝ))).const_mul |z|
  have h4 := (integrableOn_pow_mul_exp_neg_sq_div_two 4 (le_refl (0 : ℝ))).const_mul |c|
  refine (h2.add h4).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  have hexp : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp, abs_abs]
  have htri : |z * x ^ 2 - c * x ^ 4| ≤ |z| * x ^ 2 + |c| * x ^ 4 := by
    calc
      |z * x ^ 2 - c * x ^ 4| = |z * x ^ 2 + (-c) * x ^ 4| := by ring_nf
      _ ≤ |z * x ^ 2| + |(-c) * x ^ 4| := abs_add_le _ _
      _ = |z| * |x ^ 2| + |c| * |x ^ 4| := by rw [abs_mul, abs_mul, abs_neg]
      _ = |z| * x ^ 2 + |c| * x ^ 4 := by
          rw [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
  have hmul := mul_le_mul_of_nonneg_left htri hexp
  simp only [Pi.add_apply]
  linarith

/-- Nonnegativity `0 ≤ J(z, c)`. -/
theorem pairedCancelNorm_nonneg (z c : ℝ) : 0 ≤ pairedCancelNorm z c := by
  unfold pairedCancelNorm
  exact setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity

/-- Simultaneous-reflection invariance `J(-z, -c) = J(z, c)`
(`sections/acquisition.tex`, lines 823–824). -/
theorem pairedCancelNorm_neg (z c : ℝ) :
    pairedCancelNorm (-z) (-c) = pairedCancelNorm z c := by
  unfold pairedCancelNorm
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  congr 1
  have hid : (-z) * x ^ 2 - (-c) * x ^ 4 = -(z * x ^ 2 - c * x ^ 4) := by ring
  rw [hid, abs_neg]

/-- Sign invariance `J(σ z, σ c) = J(z, c)` for `σ ∈ {1, -1}`. -/
theorem pairedCancelNorm_mul_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z c : ℝ) :
    pairedCancelNorm (σ * z) (σ * c) = pairedCancelNorm z c := by
  rcases hσ with rfl | rfl
  · simp
  · simpa using pairedCancelNorm_neg z c

/-- For `z ≤ 0` and `c ≤ 0`, `J(z, c) = J(|z|, |c|)` (`sections/acquisition.tex`, line 839). -/
theorem pairedCancelNorm_of_both_nonpos {z c : ℝ} (hz : z ≤ 0) (hc : c ≤ 0) :
    pairedCancelNorm z c = pairedCancelNorm |z| |c| := by
  rw [abs_of_nonpos hz, abs_of_nonpos hc, pairedCancelNorm_neg]

/-- Subadditivity `J(z_1 + z_2, c_1 + c_2) ≤ J(z_1, c_1) + J(z_2, c_2)`. -/
theorem pairedCancelNorm_add_le (z₁ c₁ z₂ c₂ : ℝ) :
    pairedCancelNorm (z₁ + z₂) (c₁ + c₂) ≤
      pairedCancelNorm z₁ c₁ + pairedCancelNorm z₂ c₂ := by
  unfold pairedCancelNorm
  rw [← integral_add (integrableOn_pairedCancelIntegrand z₁ c₁)
    (integrableOn_pairedCancelIntegrand z₂ c₂)]
  refine setIntegral_mono_on (integrableOn_pairedCancelIntegrand (z₁ + z₂) (c₁ + c₂))
    ((integrableOn_pairedCancelIntegrand z₁ c₁).add
      (integrableOn_pairedCancelIntegrand z₂ c₂))
    measurableSet_Ioi fun x _ => ?_
  have hexp : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
  have hid : (z₁ + z₂) * x ^ 2 - (c₁ + c₂) * x ^ 4 =
      (z₁ * x ^ 2 - c₁ * x ^ 4) + (z₂ * x ^ 2 - c₂ * x ^ 4) := by ring
  have htri : |(z₁ + z₂) * x ^ 2 - (c₁ + c₂) * x ^ 4| ≤
      |z₁ * x ^ 2 - c₁ * x ^ 4| + |z₂ * x ^ 2 - c₂ * x ^ 4| := by
    rw [hid]; exact abs_add_le _ _
  have hmul := mul_le_mul_of_nonneg_left htri hexp
  linarith

/-- Nonnegative homogeneity `J(a z, a c) = a J(z, c)` for `a ≥ 0`. -/
theorem pairedCancelNorm_smul_nonneg {a : ℝ} (ha : 0 ≤ a) (z c : ℝ) :
    pairedCancelNorm (a * z) (a * c) = a * pairedCancelNorm z c := by
  unfold pairedCancelNorm
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have hid : a * z * x ^ 2 - a * c * x ^ 4 = a * (z * x ^ 2 - c * x ^ 4) := by ring
  rw [hid, abs_mul, abs_of_nonneg ha]
  ring

/-- Joint convexity of `J` on `ℝ × ℝ` (`sections/acquisition.tex`, line 823). -/
theorem convexOn_pairedCancelNorm :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => pairedCancelNorm p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb _ => ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  calc
    pairedCancelNorm (a * p.1 + b * q.1) (a * p.2 + b * q.2) ≤
        pairedCancelNorm (a * p.1) (a * p.2) + pairedCancelNorm (b * q.1) (b * q.2) :=
      pairedCancelNorm_add_le _ _ _ _
    _ = a * pairedCancelNorm p.1 p.2 + b * pairedCancelNorm q.1 q.2 := by
      rw [pairedCancelNorm_smul_nonneg ha, pairedCancelNorm_smul_nonneg hb]

/-- 1D endpoint maximum bound in `z`: for `z ∈ [z_l, z_u]`,
`J(z, c) ≤ max(J(z_l, c), J(z_u, c))`. -/
theorem pairedCancelNorm_le_max_z {z_l z z_u : ℝ} (hzl : z_l ≤ z) (hzu : z ≤ z_u) (c : ℝ) :
    pairedCancelNorm z c ≤ max (pairedCancelNorm z_l c) (pairedCancelNorm z_u c) := by
  rcases eq_or_lt_of_le (hzl.trans hzu) with heq | hlt
  · have hz : z = z_l := by linarith
    rw [hz]; exact le_max_left _ _
  · set a := (z_u - z) / (z_u - z_l)
    set b := (z - z_l) / (z_u - z_l)
    have hden : 0 < z_u - z_l := sub_pos.mpr hlt
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hzu) hden.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hzl) hden.le
    have hab : a + b = 1 := by
      dsimp [a, b]; field_simp [hden.ne']; ring
    have hz_comb : a * z_l + b * z_u = z := by
      dsimp [a, b]; field_simp [hden.ne']; ring
    have hc_comb : a * c + b * c = c := by
      calc a * c + b * c = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]
    have hconv := convexOn_pairedCancelNorm.2 (Set.mem_univ (z_l, c)) (Set.mem_univ (z_u, c))
      ha hb hab
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      hz_comb, hc_comb] at hconv
    set m := max (pairedCancelNorm z_l c) (pairedCancelNorm z_u c)
    calc
      pairedCancelNorm z c ≤ a * pairedCancelNorm z_l c + b * pairedCancelNorm z_u c := hconv
      _ ≤ a * m + b * m := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * m := by ring
      _ = m := by rw [hab, one_mul]

/-- 1D endpoint maximum bound in `c`: for `c ∈ [c_l, c_u]`,
`J(z, c) ≤ max(J(z, c_l), J(z, c_u))`. -/
theorem pairedCancelNorm_le_max_c (z : ℝ) {c_l c c_u : ℝ} (hcl : c_l ≤ c) (hcu : c ≤ c_u) :
    pairedCancelNorm z c ≤ max (pairedCancelNorm z c_l) (pairedCancelNorm z c_u) := by
  rcases eq_or_lt_of_le (hcl.trans hcu) with heq | hlt
  · have hc : c = c_l := by linarith
    rw [hc]; exact le_max_left _ _
  · set a := (c_u - c) / (c_u - c_l)
    set b := (c - c_l) / (c_u - c_l)
    have hden : 0 < c_u - c_l := sub_pos.mpr hlt
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hcu) hden.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hcl) hden.le
    have hab : a + b = 1 := by
      dsimp [a, b]; field_simp [hden.ne']; ring
    have hz_comb : a * z + b * z = z := by
      calc a * z + b * z = (a + b) * z := by ring
      _ = z := by rw [hab, one_mul]
    have hc_comb : a * c_l + b * c_u = c := by
      dsimp [a, b]; field_simp [hden.ne']; ring
    have hconv := convexOn_pairedCancelNorm.2 (Set.mem_univ (z, c_l)) (Set.mem_univ (z, c_u))
      ha hb hab
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      hz_comb, hc_comb] at hconv
    set m := max (pairedCancelNorm z c_l) (pairedCancelNorm z c_u)
    calc
      pairedCancelNorm z c ≤ a * pairedCancelNorm z c_l + b * pairedCancelNorm z c_u := hconv
      _ ≤ a * m + b * m := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * m := by ring
      _ = m := by rw [hab, one_mul]

/-- Four-corner rectangle maximum bound for `J` on `[z_l, z_u] × [c_l, c_u]`
(`sections/acquisition.tex`, lines 824–825). -/
theorem pairedCancelNorm_le_rectMax {z_l z z_u c_l c c_u : ℝ}
    (hzl : z_l ≤ z) (hzu : z ≤ z_u) (hcl : c_l ≤ c) (hcu : c ≤ c_u) :
    pairedCancelNorm z c ≤
      max (max (pairedCancelNorm z_l c_l) (pairedCancelNorm z_l c_u))
        (max (pairedCancelNorm z_u c_l) (pairedCancelNorm z_u c_u)) := by
  calc
    pairedCancelNorm z c ≤ max (pairedCancelNorm z_l c) (pairedCancelNorm z_u c) :=
      pairedCancelNorm_le_max_z hzl hzu c
    _ ≤ max (max (pairedCancelNorm z_l c_l) (pairedCancelNorm z_l c_u))
          (max (pairedCancelNorm z_u c_l) (pairedCancelNorm z_u c_u)) :=
      max_le_max (pairedCancelNorm_le_max_c z_l hcl hcu)
        (pairedCancelNorm_le_max_c z_u hcl hcu)

/-- Exact opposite-sign formula `J(z, c) = √(π / 2) * (|z| + 3 |c|)` whenever `z * c ≤ 0`
(`sections/acquisition.tex`, line 825). -/
theorem pairedCancelNorm_of_mul_nonpos {z c : ℝ} (hzc : z * c ≤ 0) :
    pairedCancelNorm z c = Real.sqrt (Real.pi / 2) * (|z| + 3 * |c|) := by
  have hpoint : ∀ x ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(x ^ 2 / 2)) * |z * x ^ 2 - c * x ^ 4| =
        |z| * (x ^ 2 * Real.exp (-(x ^ 2 / 2))) +
          |c| * (x ^ 4 * Real.exp (-(x ^ 2 / 2))) := by
    intro x _
    rcases mul_nonpos_iff.mp hzc with ⟨hz, hc⟩ | ⟨hz, hc⟩
    · have hinner : 0 ≤ z * x ^ 2 - c * x ^ 4 := by
        have h1 : 0 ≤ z * x ^ 2 := by positivity
        have h2 : c * x ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
        linarith
      rw [abs_of_nonneg hinner, abs_of_nonneg hz, abs_of_nonpos hc]
      ring
    · have hinner : z * x ^ 2 - c * x ^ 4 ≤ 0 := by
        have h1 : z * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz (by positivity)
        have h2 : 0 ≤ c * x ^ 4 := by positivity
        linarith
      rw [abs_of_nonpos hinner, abs_of_nonpos hz, abs_of_nonneg hc]
      ring
  unfold pairedCancelNorm
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint]
  have h2 := (integrableOn_pow_mul_exp_neg_sq_div_two 2 (le_refl (0 : ℝ))).const_mul |z|
  have h4 := (integrableOn_pow_mul_exp_neg_sq_div_two 4 (le_refl (0 : ℝ))).const_mul |c|
  rw [integral_add h2 h4, integral_const_mul, integral_const_mul,
    integral_Ioi_zero_sq_mul_exp, integral_Ioi_zero_pow4_mul_exp]
  ring

/-! ## Positive-quadrant decomposition, `U(z, c)`, and continued-fraction Mills bounds `V(z, c)` -/

/-- Exact positive-quadrant decomposition (`sections/acquisition.tex`, lines 845–848):
for `z, c > 0` and `r = √(z / c)`,
`J(z, c) = √(π / 2) * (z - 3 c) + 6 c r e^{-r^2/2} + 2 (3 c - z) ∫_{r}^{∞} e^{-t^2/2} dt`. -/
theorem pairedCancelNorm_pos_eq {z c : ℝ} (hz : 0 < z) (hc : 0 < c) :
    let r := Real.sqrt (z / c)
    pairedCancelNorm z c =
      Real.sqrt (Real.pi / 2) * (z - 3 * c) +
        6 * c * r * Real.exp (-(r ^ 2 / 2)) +
        2 * (3 * c - z) * ∫ t in Set.Ioi r, Real.exp (-(t ^ 2 / 2)) := by
  set r := Real.sqrt (z / c)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hz hc)
  have hr_sq : r ^ 2 = z / c := Real.sq_sqrt (div_pos hz hc).le
  have hz_cr : z = c * r ^ 2 := by rw [hr_sq]; field_simp [hc.ne']
  let g_main : ℝ → ℝ := fun x =>
    z * (x ^ 2 * Real.exp (-(x ^ 2 / 2))) - c * (x ^ 4 * Real.exp (-(x ^ 2 / 2)))
  let g_tail : ℝ → ℝ := fun x =>
    2 * (c * x ^ 4 - z * x ^ 2) * Real.exp (-(x ^ 2 / 2))
  have hpoint : ∀ x ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(x ^ 2 / 2)) * |z * x ^ 2 - c * x ^ 4| =
        g_main x + (Set.Ioi r).indicator g_tail x := by
    intro x hx
    have hx0 : 0 < x := hx
    by_cases hxr : x ∈ Set.Ioi r
    · have hgt : r < x := hxr
      have hsq_lt : r ^ 2 < x ^ 2 := by nlinarith
      have hneg : z * x ^ 2 - c * x ^ 4 ≤ 0 := by
        rw [hz_cr]
        have hfac : c * r ^ 2 * x ^ 2 - c * x ^ 4 = c * x ^ 2 * (r ^ 2 - x ^ 2) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      rw [Set.indicator_of_mem hxr, abs_of_nonpos hneg]
      dsimp [g_main, g_tail]
      ring
    · have hle : x ≤ r := not_lt.mp hxr
      have hsq_le : x ^ 2 ≤ r ^ 2 := by nlinarith
      have hnn : 0 ≤ z * x ^ 2 - c * x ^ 4 := by
        rw [hz_cr]
        have hfac : c * r ^ 2 * x ^ 2 - c * x ^ 4 = c * x ^ 2 * (r ^ 2 - x ^ 2) := by ring
        rw [hfac]
        exact mul_nonneg (by positivity) (by linarith)
      simp only [Set.indicator_apply, hxr, ↓reduceIte, add_zero]
      rw [abs_of_nonneg hnn]
      dsimp [g_main]
      ring
  have hi2_0 := integrableOn_pow_mul_exp_neg_sq_div_two 2 (le_refl (0 : ℝ))
  have hi4_0 := integrableOn_pow_mul_exp_neg_sq_div_two 4 (le_refl (0 : ℝ))
  have hi_main : IntegrableOn g_main (Set.Ioi (0 : ℝ)) :=
    (hi2_0.const_mul z).sub (hi4_0.const_mul c)
  have hi_tail_0 : IntegrableOn g_tail (Set.Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun
      ((hi4_0.const_mul (2 * c)).sub (hi2_0.const_mul (2 * z)))
      (fun x _ => by dsimp [g_tail]; ring) measurableSet_Ioi
  have hi_ind : IntegrableOn ((Set.Ioi r).indicator g_tail) (Set.Ioi (0 : ℝ)) :=
    hi_tail_0.indicator measurableSet_Ioi
  unfold pairedCancelNorm
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_add hi_main hi_ind]
  have hmain_val :
      (∫ x in Set.Ioi (0 : ℝ), g_main x) = Real.sqrt (Real.pi / 2) * (z - 3 * c) := by
    dsimp [g_main]
    rw [integral_sub (hi2_0.const_mul z) (hi4_0.const_mul c),
      integral_const_mul, integral_const_mul,
      integral_Ioi_zero_sq_mul_exp, integral_Ioi_zero_pow4_mul_exp]
    ring
  have hind_eq :
      (∫ x in Set.Ioi (0 : ℝ), (Set.Ioi r).indicator g_tail x) =
        ∫ x in Set.Ioi r, g_tail x := by
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hr.le)]
  have htail_val :
      (∫ x in Set.Ioi r, g_tail x) =
        6 * c * r * Real.exp (-(r ^ 2 / 2)) +
          2 * (3 * c - z) * ∫ t in Set.Ioi r, Real.exp (-(t ^ 2 / 2)) := by
    have hi4_r : IntegrableOn
        (fun x : ℝ => (x ^ 4 - 3) * Real.exp (-(x ^ 2 / 2))) (Set.Ioi r) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_pow_mul_exp_neg_sq_div_two 4 hr.le).sub
          ((integrableOn_exp_neg_sq_div_two hr.le).const_mul 3))
        (fun x _ => by dsimp; ring) measurableSet_Ioi
    have hi2_r : IntegrableOn
        (fun x : ℝ => (x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) (Set.Ioi r) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_pow_mul_exp_neg_sq_div_two 2 hr.le).sub
          (integrableOn_exp_neg_sq_div_two hr.le))
        (fun x _ => by dsimp; ring) measurableSet_Ioi
    have hi0_r := integrableOn_exp_neg_sq_div_two hr.le
    have h12 : IntegrableOn
        (fun x : ℝ => 2 * c * ((x ^ 4 - 3) * Real.exp (-(x ^ 2 / 2))) -
          2 * z * ((x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2)))) (Set.Ioi r) :=
      (hi4_r.const_mul (2 * c)).sub (hi2_r.const_mul (2 * z))
    have h3 : IntegrableOn
        (fun x : ℝ => 2 * (3 * c - z) * Real.exp (-(x ^ 2 / 2))) (Set.Ioi r) :=
      hi0_r.const_mul (2 * (3 * c - z))
    have hsplit : (∫ x in Set.Ioi r, g_tail x) =
        ∫ x in Set.Ioi r,
          (2 * c * ((x ^ 4 - 3) * Real.exp (-(x ^ 2 / 2))) -
            2 * z * ((x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2)))) +
          2 * (3 * c - z) * Real.exp (-(x ^ 2 / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      dsimp [g_tail]; ring
    rw [hsplit, integral_add h12 h3,
      integral_sub (hi4_r.const_mul (2 * c)) (hi2_r.const_mul (2 * z)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioi_pow4_sub_three_mul_exp hr.le, integral_Ioi_sq_sub_one_mul_exp hr.le,
      hz_cr]
    ring
  rw [hmain_val, hind_eq, htail_val]
  ring

/-- Algebraic identity `c * √(z / c) = √(z * c)` for `z ≥ 0` and `c > 0`. -/
theorem mul_sqrt_div_eq_sqrt_mul {z c : ℝ} (hz : 0 ≤ z) (hc : 0 < c) :
    c * Real.sqrt (z / c) = Real.sqrt (z * c) := by
  have hsq : (c * Real.sqrt (z / c)) ^ 2 = Real.sqrt (z * c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hz hc.le), Real.sq_sqrt (mul_nonneg hz hc.le)]
    field_simp [hc.ne']
  have h1 : 0 ≤ c * Real.sqrt (z / c) := by positivity
  have h2 : 0 ≤ Real.sqrt (z * c) := by positivity
  nlinarith

/-- First positive-quadrant upper bound `U(z, c) = √(π / 2) |z - 3 c| + 6 √(z c) e^{-(z / c) / 2}`
(`sections/acquisition.tex`, line 833). -/
def pairedCancelU (z c : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * |z - 3 * c| +
    6 * Real.sqrt (z * c) * Real.exp (-((z / c) / 2))

/-- Proof of `J(z, c) ≤ U(z, c)` for `z, c > 0` (Lemma `j:local:entry189:mills`, eq. 833). -/
theorem pairedCancelNorm_le_U {z c : ℝ} (hz : 0 < z) (hc : 0 < c) :
    pairedCancelNorm z c ≤ pairedCancelU z c := by
  rw [pairedCancelNorm_pos_eq hz hc]
  set r := Real.sqrt (z / c)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hz hc)
  have hr_sq : r ^ 2 = z / c := Real.sq_sqrt (div_pos hz hc).le
  have hcr : 6 * c * r = 6 * Real.sqrt (z * c) := by
    calc 6 * c * r = 6 * (c * Real.sqrt (z / c)) := by ring
    _ = 6 * Real.sqrt (z * c) := by rw [mul_sqrt_div_eq_sqrt_mul hz.le hc]
  set T := ∫ t in Set.Ioi r, Real.exp (-(t ^ 2 / 2))
  have hT_nn : 0 ≤ T := setIntegral_nonneg measurableSet_Ioi fun x _ => (Real.exp_pos _).le
  have hT_le : T ≤ Real.sqrt (Real.pi / 2) := by
    calc
      T ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 / 2)) :=
        setIntegral_mono_set (integrableOn_exp_neg_sq_div_two (le_refl 0))
          (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (Set.Ioi_subset_Ioi hr.le).eventuallyLE
      _ = Real.sqrt (Real.pi / 2) := integral_Ioi_zero_exp_neg_sq_div_two
  unfold pairedCancelU
  rw [hcr, hr_sq]
  rcases le_or_gt (3 * c) z with h3c | h3c
  · rw [abs_of_nonneg (sub_nonneg.mpr h3c)]
    have hterm : 2 * (3 * c - z) * T ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hT_nn
    linarith
  · rw [abs_of_neg (sub_neg.mpr h3c)]
    have hterm : 2 * (3 * c - z) * T ≤ 2 * (3 * c - z) * Real.sqrt (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left hT_le (by linarith)
    linarith

/-- Backward denominator recurrence `d_j = 1 + j / (x d_{j+1})` starting from `d_{j+n} = 1`
(`sections/acquisition.tex`, line 828). -/
def millsDenomFrom (j : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => 1 + (j : ℝ) / (x * millsDenomFrom (j + 1) n x)

/-- Terminal denominator `d_1` for truncation order `k` (`d_{k+1} = 1`, `j = k, ..., 1`). -/
def millsDenom (k : ℕ) (x : ℝ) : ℝ :=
  millsDenomFrom 1 k x

/-- Truncated continued-fraction Mills-ratio approximation `m_k(x) = d_1^{-1}`
(`sections/acquisition.tex`, line 829). -/
def millsContinuedFraction (k : ℕ) (x : ℝ) : ℝ :=
  (millsDenom k x)⁻¹

/-- Second positive-quadrant upper bound `V(z, c)` with `k = 11` for `x = z / c ≥ 3`
and `k = 12` for `x < 3` (`sections/acquisition.tex`, lines 834–838). -/
def pairedCancelV (z c : ℝ) : ℝ :=
  let x := z / c
  let k : ℕ := if 3 ≤ x then 11 else 12
  Real.sqrt (Real.pi / 2) * (z - 3 * c) +
    Real.sqrt (z * c) * Real.exp (-(x / 2)) *
      (6 + 2 * (3 - x) / x * millsContinuedFraction k x)

/-- Every backward denominator `millsDenomFrom j n x` is at least `1` when `x > 0`. -/
theorem one_le_millsDenomFrom (j n : ℕ) {x : ℝ} (hx : 0 < x) :
    1 ≤ millsDenomFrom j n x := by
  induction n generalizing j with
  | zero => simp [millsDenomFrom]
  | succ n ih =>
    simp only [millsDenomFrom]
    have hd : 0 < millsDenomFrom (j + 1) n x := lt_of_lt_of_le zero_lt_one (ih (j + 1))
    have hfrac : 0 ≤ (j : ℝ) / (x * millsDenomFrom (j + 1) n x) := by positivity
    linarith

/-- Strict lower bound `1 < millsDenomFrom j (n + 1) x` when `1 ≤ j` and `x > 0`. -/
theorem one_lt_millsDenomFrom_succ {j : ℕ} (hj : 1 ≤ j) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    1 < millsDenomFrom j (n + 1) x := by
  simp only [millsDenomFrom]
  have hd : 0 < millsDenomFrom (j + 1) n x :=
    lt_of_lt_of_le zero_lt_one (one_le_millsDenomFrom (j + 1) n hx)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hfrac : 0 < (j : ℝ) / (x * millsDenomFrom (j + 1) n x) :=
    div_pos hj_pos (mul_pos hx hd)
  linarith

/-- For `x > 0` and any `k : ℕ`, `0 < m_k(x) ≤ 1`, and `m_{k+1}(x) < 1`. -/
theorem millsContinuedFraction_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < millsContinuedFraction k x := by
  unfold millsContinuedFraction millsDenom
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_millsDenomFrom 1 k hx))

theorem millsContinuedFraction_succ_lt_one (k : ℕ) {x : ℝ} (hx : 0 < x) :
    millsContinuedFraction (k + 1) x < 1 := by
  unfold millsContinuedFraction millsDenom
  exact inv_lt_one_of_one_lt₀ (one_lt_millsDenomFrom_succ le_rfl k hx)

/-- Strict positivity `4 < 6 + 2 (3 - x) / x * m_k(x)` of the parenthesized factor in `V(z, c)`
(`sections/acquisition.tex`, lines 838–839 and 861–863). -/
theorem four_lt_pairedCancelV_factor {x : ℝ} (hx : 0 < x) :
    4 < 6 + 2 * (3 - x) / x *
      millsContinuedFraction (if 3 ≤ x then 11 else 12) x := by
  by_cases hx3 : 3 ≤ x
  · simp only [hx3, ↓reduceIte]
    have hm_pos : 0 < millsContinuedFraction 11 x := millsContinuedFraction_pos 11 hx
    have hm_lt : millsContinuedFraction 11 x < 1 := millsContinuedFraction_succ_lt_one 10 hx
    have hcoeff_nonpos : 2 * (3 - x) / x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le
    have h1 : 2 * (3 - x) / x ≤ 2 * (3 - x) / x * millsContinuedFraction 11 x := by
      nlinarith
    have h2 : 4 < 6 + 2 * (3 - x) / x := by
      have hid : 6 + 2 * (3 - x) / x = 4 + 6 / x := by field_simp [hx.ne']; ring
      have h6x : 0 < 6 / x := by positivity
      linarith
    linarith
  · simp only [hx3, ↓reduceIte]
    have hm_pos : 0 < millsContinuedFraction 12 x := millsContinuedFraction_pos 12 hx
    have hterm : 0 < 2 * (3 - x) / x * millsContinuedFraction 12 x :=
      mul_pos (div_pos (by linarith) hx) hm_pos
    linarith

/-- Shifted Mills moment `I_i(r) = ∫_{r}^{∞} (t - r)^i e^{(r^2 - t^2)/2} dt`
(`sections/acquisition.tex`, line 851). -/
def millsMoment (i : ℕ) (r : ℝ) : ℝ :=
  ∫ t in Set.Ioi r, (t - r) ^ i * Real.exp ((r ^ 2 - t ^ 2) / 2)

/-- Integrability of `(t - r)^i e^{(r^2 - t^2)/2}` on `(r, ∞)` for `r ≥ 0`. -/
theorem integrableOn_millsMoment (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ => (t - r) ^ i * Real.exp ((r ^ 2 - t ^ 2) / 2)) (Set.Ioi r) := by
  have hdom : IntegrableOn
      (fun t : ℝ => Real.exp (r ^ 2 / 2) * (t ^ i * Real.exp (-(t ^ 2 / 2)))) (Set.Ioi r) :=
    (integrableOn_pow_mul_exp_neg_sq_div_two i hr).const_mul (Real.exp (r ^ 2 / 2))
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htr : 0 ≤ t - r := sub_nonneg.mpr (le_of_lt ht)
  have ht_ge : t - r ≤ t := by linarith
  have hpow : (t - r) ^ i ≤ t ^ i := pow_le_pow_left₀ htr ht_ge i
  have hexp_eq : Real.exp ((r ^ 2 - t ^ 2) / 2) =
      Real.exp (r ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg htr i) (Real.exp_pos _).le),
    hexp_eq]
  have hexp_nn : 0 ≤ Real.exp (r ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow hexp_nn
  linarith

/-- Relation `I_0(r) = e^{r^2/2} ∫_{r}^{∞} e^{-t^2/2} dt` (`sections/acquisition.tex`, line 855). -/
theorem millsMoment_zero_eq (r : ℝ) :
    millsMoment 0 r = Real.exp (r ^ 2 / 2) * ∫ t in Set.Ioi r, Real.exp (-(t ^ 2 / 2)) := by
  unfold millsMoment
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [pow_zero, one_mul]
  rw [← Real.exp_add]
  congr 1; ring

/-- Strict positivity `0 < I_i(r)` for every `i : ℕ` and `r ≥ 0`. -/
theorem millsMoment_pos (i : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 < millsMoment i r := by
  unfold millsMoment
  have hsub : Set.Ioc (r + 1) (r + 2) ⊆ Set.Ioi r := fun t ht =>
    lt_trans (by linarith : r < r + 1) ht.1
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi r)]
      fun t : ℝ => (t - r) ^ i * Real.exp ((r ^ 2 - t ^ 2) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htr : 0 ≤ t - r := sub_nonneg.mpr (le_of_lt ht)
    exact mul_nonneg (pow_nonneg htr i) (Real.exp_pos _).le
  have hle_set :
      (∫ t in Set.Ioc (r + 1) (r + 2),
          (t - r) ^ i * Real.exp ((r ^ 2 - t ^ 2) / 2)) ≤
        ∫ t in Set.Ioi r, (t - r) ^ i * Real.exp ((r ^ 2 - t ^ 2) / 2) :=
    setIntegral_mono_set (integrableOn_millsMoment i hr) hnn_ae hsub.eventuallyLE
  have hconst_int : IntegrableOn (fun _ : ℝ => Real.exp (-2 * r - 2))
      (Set.Ioc (r + 1) (r + 2)) := by
    rw [integrableOn_const_iff]
    right
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hlow_on :
      (∫ _ in Set.Ioc (r + 1) (r + 2), Real.exp (-2 * r - 2)) ≤
        ∫ t in Set.Ioc (r + 1) (r + 2),
          (t - r) ^ i * Real.exp ((r ^ 2 - t ^ 2) / 2) := by
    refine setIntegral_mono_on hconst_int
      ((integrableOn_millsMoment i hr).mono_set hsub) measurableSet_Ioc fun t ht => ?_
    have ht1 : r + 1 < t := ht.1
    have ht2 : t ≤ r + 2 := ht.2
    have hpow : 1 ≤ (t - r) ^ i := one_le_pow₀ (by linarith)
    have hexp : Real.exp (-2 * r - 2) ≤ Real.exp ((r ^ 2 - t ^ 2) / 2) := by
      apply Real.exp_le_exp.mpr
      have htsq : t ^ 2 ≤ (r + 2) ^ 2 := by nlinarith
      linarith
    calc
      Real.exp (-2 * r - 2) = 1 * Real.exp (-2 * r - 2) := (one_mul _).symm
      _ ≤ (t - r) ^ i * Real.exp ((r ^ 2 - t ^ 2) / 2) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
  have hconst_val :
      (∫ _ in Set.Ioc (r + 1) (r + 2), Real.exp (-2 * r - 2)) = Real.exp (-2 * r - 2) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  linarith [Real.exp_pos (-2 * r - 2)]

/-- Derivative helper for `y ↦ exp((r^2 - y^2) / 2)`. -/
theorem hasDerivAt_exp_mills (r x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp ((r ^ 2 - y ^ 2) / 2))
      (-x * Real.exp ((r ^ 2 - x ^ 2) / 2)) x := by
  have hfun : (fun y : ℝ => Real.exp ((r ^ 2 - y ^ 2) / 2)) =
      fun y : ℝ => Real.exp (r ^ 2 / 2) * Real.exp (-(y ^ 2 / 2)) := by
    funext y; rw [← Real.exp_add]; congr 1; ring
  rw [hfun]
  convert (hasDerivAt_exp_neg_sq_div_two x).const_mul (Real.exp (r ^ 2 / 2)) using 1
  have hexp : Real.exp ((r ^ 2 - x ^ 2) / 2) =
      Real.exp (r ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

/-- Derivative helper for `y ↦ (y - r)^(m + 1)`. -/
theorem hasDerivAt_sub_pow_succ (r : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y - r) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (x - r) ^ m) x := by
  induction m with
  | zero =>
    convert (hasDerivAt_id' x).sub_const r using 1
    · funext y; simp
    · simp
  | succ m ih =>
    convert ih.mul ((hasDerivAt_id' x).sub_const r) using 1
    · funext y; simp [pow_succ]
    · push_cast; ring

/-- Base Mills moment recurrence `r I_0(r) + I_1(r) = 1` for `r ≥ 0`
(`sections/acquisition.tex`, line 854). -/
theorem millsMoment_zero_one_rec {r : ℝ} (hr : 0 ≤ r) :
    r * millsMoment 0 r + millsMoment 1 r = 1 := by
  let G : ℝ → ℝ := fun t => -Real.exp ((r ^ 2 - t ^ 2) / 2)
  let G' : ℝ → ℝ := fun t =>
    r * ((t - r) ^ 0 * Real.exp ((r ^ 2 - t ^ 2) / 2)) +
      (t - r) ^ 1 * Real.exp ((r ^ 2 - t ^ 2) / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => -Real.exp ((r ^ 2 - y ^ 2) / 2))
        (t * Real.exp ((r ^ 2 - t ^ 2) / 2)) t := by
      convert (hasDerivAt_exp_mills r t).const_mul (-1 : ℝ) using 1
      · funext y; simp
      · ring
    convert h1 using 1
    dsimp [G']; ring
  have hG_int : IntegrableOn G (Set.Ioi r) := by
    refine (integrableOn_millsMoment 0 hr).neg.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [G]; simp
  have hG'_int : IntegrableOn G' (Set.Ioi r) :=
    ((integrableOn_millsMoment 0 hr).const_mul r).add (integrableOn_millsMoment 1 hr)
  have htend : Tendsto G atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hderiv t) hG'_int hG_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hG'_int htend
  have hGr : 0 - G r = 1 := by dsimp [G]; simp
  rw [hGr] at hftc
  have hsplit :
      (∫ t in Set.Ioi r, G' t) = r * millsMoment 0 r + millsMoment 1 r := by
    dsimp [G']
    rw [integral_add ((integrableOn_millsMoment 0 hr).const_mul r)
      (integrableOn_millsMoment 1 hr), integral_const_mul]
    rfl
  linarith

/-- Higher Mills moment recurrence `r I_{m+1}(r) + I_{m+2}(r) = (m + 1) I_m(r)` for `r ≥ 0`
(`sections/acquisition.tex`, line 854). -/
theorem millsMoment_succ_rec (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r * millsMoment (m + 1) r + millsMoment (m + 2) r =
      ((m + 1 : ℕ) : ℝ) * millsMoment m r := by
  let G : ℝ → ℝ := fun t => -((t - r) ^ (m + 1)) * Real.exp ((r ^ 2 - t ^ 2) / 2)
  let G' : ℝ → ℝ := fun t =>
    (r * ((t - r) ^ (m + 1) * Real.exp ((r ^ 2 - t ^ 2) / 2)) +
        (t - r) ^ (m + 2) * Real.exp ((r ^ 2 - t ^ 2) / 2)) -
      ((m + 1 : ℕ) : ℝ) * ((t - r) ^ m * Real.exp ((r ^ 2 - t ^ 2) / 2))
  have hderiv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    have hp : HasDerivAt (fun y : ℝ => -((y - r) ^ (m + 1)))
        (-(((m + 1 : ℕ) : ℝ) * (t - r) ^ m)) t := by
      convert (hasDerivAt_sub_pow_succ r m t).const_mul (-1 : ℝ) using 1
      · funext y; simp
      · ring
    convert hp.mul (hasDerivAt_exp_mills r t) using 1
    dsimp [G']; ring
  have hG_int : IntegrableOn G (Set.Ioi r) := by
    refine (integrableOn_millsMoment (m + 1) hr).neg.congr_fun
      (fun t _ => by dsimp [G]; ring) measurableSet_Ioi
  have hi_m1 : IntegrableOn
      (fun t : ℝ => r * ((t - r) ^ (m + 1) * Real.exp ((r ^ 2 - t ^ 2) / 2))) (Set.Ioi r) :=
    (integrableOn_millsMoment (m + 1) hr).const_mul r
  have hi_m2 : IntegrableOn
      (fun t : ℝ => (t - r) ^ (m + 2) * Real.exp ((r ^ 2 - t ^ 2) / 2)) (Set.Ioi r) :=
    integrableOn_millsMoment (m + 2) hr
  have hi_sum : IntegrableOn
      (fun t : ℝ => r * ((t - r) ^ (m + 1) * Real.exp ((r ^ 2 - t ^ 2) / 2)) +
        (t - r) ^ (m + 2) * Real.exp ((r ^ 2 - t ^ 2) / 2)) (Set.Ioi r) :=
    hi_m1.add hi_m2
  have hi_m0 : IntegrableOn
      (fun t : ℝ => ((m + 1 : ℕ) : ℝ) * ((t - r) ^ m * Real.exp ((r ^ 2 - t ^ 2) / 2)))
      (Set.Ioi r) :=
    (integrableOn_millsMoment m hr).const_mul ((m + 1 : ℕ) : ℝ)
  have hG'_int : IntegrableOn G' (Set.Ioi r) := hi_sum.sub hi_m0
  have htend : Tendsto G atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hderiv t) hG'_int hG_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hG'_int htend
  have hGr : 0 - G r = 0 := by dsimp [G]; simp
  rw [hGr] at hftc
  have hsplit :
      (∫ t in Set.Ioi r, G' t) =
        r * millsMoment (m + 1) r + millsMoment (m + 2) r -
          ((m + 1 : ℕ) : ℝ) * millsMoment m r := by
    dsimp [G']
    rw [integral_sub hi_sum hi_m0, integral_add hi_m1 hi_m2,
      integral_const_mul, integral_const_mul]
    rfl
  linarith

/-- Exact un-truncated denominator `1 + I_j(r) / (r I_{j-1}(r))` for the Mills continued fraction. -/
def millsTrueDenom (j : ℕ) (r : ℝ) : ℝ :=
  1 + millsMoment j r / (r * millsMoment (j - 1) r)

/-- Strict lower bound `1 < millsTrueDenom j r` for `r > 0`. -/
theorem one_lt_millsTrueDenom (j : ℕ) {r : ℝ} (hr : 0 < r) :
    1 < millsTrueDenom j r := by
  unfold millsTrueDenom
  have hnum : 0 < millsMoment j r := millsMoment_pos j hr.le
  have hden : 0 < r * millsMoment (j - 1) r := mul_pos hr (millsMoment_pos (j - 1) hr.le)
  have hdiv : 0 < millsMoment j r / (r * millsMoment (j - 1) r) := div_pos hnum hden
  linarith

/-- Terminal relation `(millsTrueDenom 1 r)⁻¹ = r I_0(r)` for `r > 0`. -/
theorem inv_millsTrueDenom_one {r : ℝ} (hr : 0 < r) :
    (millsTrueDenom 1 r)⁻¹ = r * millsMoment 0 r := by
  have hm0 : 0 < millsMoment 0 r := millsMoment_pos 0 hr.le
  have hrm0 : r * millsMoment 0 r ≠ 0 := (mul_pos hr hm0).ne'
  have hrec := millsMoment_zero_one_rec hr.le
  have hd1 : millsTrueDenom 1 r = 1 / (r * millsMoment 0 r) := by
    unfold millsTrueDenom
    simp only [Nat.sub_self]
    field_simp [hrm0]
    linarith
  rw [hd1, one_div, inv_inv]

/-- Exact backward step `millsTrueDenom j r = 1 + j / (r^2 * millsTrueDenom (j + 1) r)`
for `j ≥ 1` and `r > 0`. -/
theorem millsTrueDenom_step {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) :
    millsTrueDenom j r = 1 + (j : ℝ) / (r ^ 2 * millsTrueDenom (j + 1) r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hm0 : 0 < millsMoment m r := millsMoment_pos m hr.le
  have hm1 : 0 < millsMoment (m + 1) r := millsMoment_pos (m + 1) hr.le
  have hd_pos : 0 < millsTrueDenom (m + 2) r :=
    lt_trans zero_lt_one (one_lt_millsTrueDenom (m + 2) hr)
  have hrec := millsMoment_succ_rec m hr.le
  have hd_next : millsTrueDenom (m + 2) r =
      ((m + 1 : ℕ) : ℝ) * millsMoment m r / (r * millsMoment (m + 1) r) := by
    unfold millsTrueDenom
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    field_simp [hr.ne', hm1.ne']
    linarith
  conv_lhs => unfold millsTrueDenom
  have hsub0 : m + 1 - 1 = m := by omega
  rw [hsub0]
  have hfrac :
      ((m + 1 : ℕ) : ℝ) / (r ^ 2 * millsTrueDenom (m + 2) r) =
        millsMoment (m + 1) r / (r * millsMoment m r) := by
    rw [hd_next]
    have hm1_cast : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr.ne', hm0.ne', hm1.ne', hm1_cast]
  rw [← hfrac]

/-- Alternating parity comparison between truncated and exact Mills denominators (`r > 0`):
even step counts underestimate `millsTrueDenom`, odd step counts overestimate it. -/
theorem millsDenomFrom_parity_bounds (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ {j : ℕ}, 1 ≤ j →
      (Even n → millsDenomFrom j n (r ^ 2) ≤ millsTrueDenom j r) ∧
        (Odd n → millsTrueDenom j r ≤ millsDenomFrom j n (r ^ 2)) := by
  induction n with
  | zero =>
    intro j _
    refine ⟨fun _ => ?_, fun hodd => by cases Nat.not_odd_zero hodd⟩
    simp only [millsDenomFrom]
    exact (one_lt_millsTrueDenom j hr).le
  | succ n ih =>
    intro j hj
    have hj1 : 1 ≤ j + 1 := by omega
    obtain ⟨ih_even, ih_odd⟩ := ih hj1
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
    have htrue_pos : 0 < millsTrueDenom (j + 1) r :=
      lt_trans zero_lt_one (one_lt_millsTrueDenom (j + 1) hr)
    have htrunc_pos : 0 < millsDenomFrom (j + 1) n (r ^ 2) :=
      lt_of_lt_of_le zero_lt_one (one_le_millsDenomFrom (j + 1) n hr2)
    refine ⟨fun heven => ?_, fun hodd => ?_⟩
    · have hn_odd : Odd n := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ho
        · obtain ⟨m, hm⟩ := heven
          omega
        · exact ho
      have hcmp := ih_odd hn_odd
      rw [millsDenomFrom, millsTrueDenom_step hj hr]
      have hdiv : (j : ℝ) / (r ^ 2 * millsDenomFrom (j + 1) n (r ^ 2)) ≤
          (j : ℝ) / (r ^ 2 * millsTrueDenom (j + 1) r) :=
        div_le_div_of_nonneg_left hj_nn (mul_pos hr2 htrue_pos)
          (mul_le_mul_of_nonneg_left hcmp hr2.le)
      linarith
    · have hn_even : Even n := by
        rcases Nat.even_or_odd n with he | ⟨k, rfl⟩
        · exact he
        · obtain ⟨m, hm⟩ := hodd
          omega
      have hcmp := ih_even hn_even
      rw [millsDenomFrom, millsTrueDenom_step hj hr]
      have hdiv : (j : ℝ) / (r ^ 2 * millsTrueDenom (j + 1) r) ≤
          (j : ℝ) / (r ^ 2 * millsDenomFrom (j + 1) n (r ^ 2)) :=
        div_le_div_of_nonneg_left hj_nn (mul_pos hr2 htrunc_pos)
          (mul_le_mul_of_nonneg_left hcmp hr2.le)
      linarith

/-- Odd truncations of `m_k(r^2)` are lower bounds for `r e^{r^2/2} ∫_{r}^{∞} e^{-t^2/2} dt`
(`sections/acquisition.tex`, lines 857–859). -/
theorem millsContinuedFraction_le_of_odd {k : ℕ} (hk : Odd k) {r : ℝ} (hr : 0 < r) :
    millsContinuedFraction k (r ^ 2) ≤
      r * Real.exp (r ^ 2 / 2) * ∫ t in Set.Ioi r, Real.exp (-(t ^ 2 / 2)) := by
  have hd_le := (millsDenomFrom_parity_bounds k hr le_rfl).2 hk
  have htrue_pos : 0 < millsTrueDenom 1 r := lt_trans zero_lt_one (one_lt_millsTrueDenom 1 hr)
  have hinv : (millsDenom k (r ^ 2))⁻¹ ≤ (millsTrueDenom 1 r)⁻¹ :=
    inv_anti₀ htrue_pos hd_le
  rw [inv_millsTrueDenom_one hr, millsMoment_zero_eq, ← mul_assoc] at hinv
  exact hinv

/-- Even truncations of `m_k(r^2)` are upper bounds for `r e^{r^2/2} ∫_{r}^{∞} e^{-t^2/2} dt`
(`sections/acquisition.tex`, lines 857–859). -/
theorem le_millsContinuedFraction_of_even {k : ℕ} (hk : Even k) {r : ℝ} (hr : 0 < r) :
    r * Real.exp (r ^ 2 / 2) * ∫ t in Set.Ioi r, Real.exp (-(t ^ 2 / 2)) ≤
      millsContinuedFraction k (r ^ 2) := by
  have hd_le := (millsDenomFrom_parity_bounds k hr le_rfl).1 hk
  have htrunc_pos : 0 < millsDenom k (r ^ 2) :=
    lt_of_lt_of_le zero_lt_one (one_le_millsDenomFrom 1 k (sq_pos_of_pos hr))
  have hinv : (millsTrueDenom 1 r)⁻¹ ≤ (millsDenom k (r ^ 2))⁻¹ :=
    inv_anti₀ htrunc_pos hd_le
  rw [inv_millsTrueDenom_one hr, millsMoment_zero_eq, ← mul_assoc] at hinv
  exact hinv

/-- Proof of `J(z, c) ≤ V(z, c)` for `z, c > 0` (Lemma `j:local:entry189:mills`, eq. 834–838). -/
theorem pairedCancelNorm_le_V {z c : ℝ} (hz : 0 < z) (hc : 0 < c) :
    pairedCancelNorm z c ≤ pairedCancelV z c := by
  rw [pairedCancelNorm_pos_eq hz hc]
  set x := z / c
  have hx : 0 < x := div_pos hz hc
  set r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hr_sq : r ^ 2 = x := Real.sq_sqrt hx.le
  have hcr : c * r = Real.sqrt (z * c) := mul_sqrt_div_eq_sqrt_mul hz.le hc
  set T := ∫ t in Set.Ioi r, Real.exp (-(t ^ 2 / 2))
  set M := r * Real.exp (r ^ 2 / 2) * T
  have htail_rewrite :
      6 * c * r * Real.exp (-(r ^ 2 / 2)) + 2 * (3 * c - z) * T =
        Real.sqrt (z * c) * Real.exp (-(x / 2)) * (6 + 2 * (3 - x) / x * M) := by
    have hz_cx : z = c * x := by dsimp [x]; field_simp [hc.ne']
    have hexp_cancel : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp [M]
    rw [← hcr, hr_sq, hz_cx]
    have hcalc :
        c * r * Real.exp (-(x / 2)) *
            (6 + 2 * (3 - x) / x * (r * Real.exp (x / 2) * T)) =
          6 * c * r * Real.exp (-(x / 2)) +
            2 * c * (3 - x) * (r ^ 2 / x) * (Real.exp (-(x / 2)) * Real.exp (x / 2)) * T := by
      ring
    rw [hcalc, hr_sq, div_self hx.ne', hexp_cancel]
    ring
  unfold pairedCancelV
  change Real.sqrt (Real.pi / 2) * (z - 3 * c) +
      6 * c * r * Real.exp (-(r ^ 2 / 2)) + 2 * (3 * c - z) * T ≤
    Real.sqrt (Real.pi / 2) * (z - 3 * c) +
      Real.sqrt (z * c) * Real.exp (-(x / 2)) *
        (6 + 2 * (3 - x) / x * millsContinuedFraction (if 3 ≤ x then 11 else 12) x)
  have hpref : 0 ≤ Real.sqrt (z * c) * Real.exp (-(x / 2)) := by positivity
  by_cases hx3 : 3 ≤ x
  · simp only [hx3, ↓reduceIte]
    have hodd11 : Odd (11 : ℕ) := ⟨5, by norm_num⟩
    have hm_le : millsContinuedFraction 11 x ≤ M := by
      rw [← hr_sq]; exact millsContinuedFraction_le_of_odd hodd11 hr
    have hcoeff_nonpos : 2 * (3 - x) / x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le
    have hfac : 6 + 2 * (3 - x) / x * M ≤
        6 + 2 * (3 - x) / x * millsContinuedFraction 11 x := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfac hpref
    linarith [htail_rewrite]
  · simp only [hx3, ↓reduceIte]
    have heven12 : Even (12 : ℕ) := ⟨6, by norm_num⟩
    have hm_ge : M ≤ millsContinuedFraction 12 x := by
      rw [← hr_sq]; exact le_millsContinuedFraction_of_even heven12 hr
    have hcoeff_pos : 0 ≤ 2 * (3 - x) / x :=
      div_nonneg (by linarith) hx.le
    have hfac : 6 + 2 * (3 - x) / x * M ≤
        6 + 2 * (3 - x) / x * millsContinuedFraction 12 x := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfac hpref
    linarith [htail_rewrite]

/-- Combined positive-quadrant bound `J(z, c) ≤ min(U(z, c), V(z, c))` for `z, c > 0`. -/
theorem pairedCancelNorm_le_min_UV {z c : ℝ} (hz : 0 < z) (hc : 0 < c) :
    pairedCancelNorm z c ≤ min (pairedCancelU z c) (pairedCancelV z c) :=
  le_min (pairedCancelNorm_le_U hz hc) (pairedCancelNorm_le_V hz hc)

/-- Outward rational-`√(π / 2)` enclosure of `J(z, c)` (`sections/acquisition.tex`, lines 866–871),
using `5 / 4 < √(π / 2) < 251 / 200` (`C10`) and arbitrary upward bounds `s_u ≥ √(z c)`
and `e_u ≥ e^{-(z / c) / 2}` when `z, c > 0`. -/
theorem pairedCancelNorm_le_outward_V {z c s_u e_u : ℝ}
    (hz : 0 < z) (hc : 0 < c)
    (hsu : Real.sqrt (z * c) ≤ s_u)
    (heu : Real.exp (-((z / c) / 2)) ≤ e_u) :
    let x := z / c
    let k : ℕ := if 3 ≤ x then 11 else 12
    let I_dir : ℝ := if z - 3 * c < 0 then 5 / 4 else 251 / 200
    pairedCancelNorm z c ≤
      I_dir * (z - 3 * c) +
        s_u * e_u * (6 + 2 * (3 - x) / x * millsContinuedFraction k x) := by
  dsimp only
  have hv := pairedCancelNorm_le_V hz hc
  unfold pairedCancelV at hv
  dsimp only at hv
  set x := z / c
  have hx : 0 < x := div_pos hz hc
  have hfac_pos : 0 < 6 + 2 * (3 - x) / x *
      millsContinuedFraction (if 3 ≤ x then 11 else 12) x :=
    lt_trans (by norm_num : (0 : ℝ) < 4) (four_lt_pairedCancelV_factor hx)
  have hI_part :
      Real.sqrt (Real.pi / 2) * (z - 3 * c) ≤
        (if z - 3 * c < 0 then (5 / 4 : ℝ) else 251 / 200) * (z - 3 * c) := by
    by_cases hlt : z - 3 * c < 0
    · simp only [hlt, ↓reduceIte]
      nlinarith [certFourierConstSqrtPi2_lower]
    · simp only [hlt, ↓reduceIte]
      nlinarith [certFourierConstSqrtPi2_upper]
  have hse : Real.sqrt (z * c) * Real.exp (-(x / 2)) ≤ s_u * e_u :=
    mul_le_mul hsu heu (Real.exp_pos _).le (( by positivity : (0 : ℝ) ≤ Real.sqrt (z * c) ).trans hsu)
  have htail_part := mul_le_mul_of_nonneg_right hse hfac_pos.le
  linarith

/-- **End-to-end paired cancellation rectangle bound on `StandardizedLaw P`**
combining Proposition `j:local:paired-rectangle` (`paired_rectangle_exists_sign`) with
Lemma `j:local:entry189:mills` (`pairedCancelNorm_mul_sign`, `pairedCancelNorm_le_rectMax`):
without assuming any sign on `γ = E[X^3]`, `J(z(P), c(P))` is bounded by the largest of the
four corner values on `[z_l, z_u] × [c_l, c_u]`. -/
theorem StandardizedLaw.pairedCancelNorm_le_rect_corners
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R M E₅ γ_l g : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R) :
    let z_l := pairedRectZL R M E₅ γ_l g
    let z_u := pairedRectZU R M E₅ g
    let c_l := pairedRectCL M γ_l
    let c_u := pairedRectCU γ_l g
    pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤
      max (max (pairedCancelNorm z_l c_l) (pairedCancelNorm z_l c_u))
        (max (pairedCancelNorm z_u c_l) (pairedCancelNorm z_u c_u)) := by
  obtain ⟨_, _, _, _, σ, hσ, hzl, hzu, hcl, hcu, _⟩ :=
    hP.paired_rectangle_exists_sign hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g
  rw [← pairedCancelNorm_mul_sign hσ]
  exact pairedCancelNorm_le_rectMax hzl hzu hcl hcu

/-! ## Paired LOW floor monotonicity (`j:local:fourier:paired`) and Fourier linear cap (`j:local:entry:remainder`) -/

/-- Paired LOW constant term `L_0` (`sections/acquisition.tex`, eq. 883–884). -/
def pairedLowL0 (F_N J_u I_u aStar Z g N : ℝ) : ℝ :=
  F_N * J_u + F_N * I_u / (N - 1) * (35 * aStar * g ^ 3 / 48 + 35 * Z * g ^ 2 / 24) +
    251 * g ^ 3 / 17280

/-- Paired LOW threshold-linear slope `L_H` (`sections/acquisition.tex`, eq. 885). -/
def pairedLowLH (F_N I_u aStar Z g N : ℝ) : ℝ :=
  F_N * I_u * (aStar + 5 * Z * g / (2 * (N - 1))) + 251 * g ^ 2 / 4800

/-- Common sixth-order envelope `E` (`sections/acquisition.tex`, line 888). -/
def pairedLowE (M₆ g : ℝ) : ℝ :=
  M₆ / 720 + g ^ 2 / 72 + (1 / 2 + g ^ 2 / 144) ^ 3 / 5

/-- Common lower-tail envelope `B = a_* + Z / 2 + E / 4` (`sections/acquisition.tex`, line 889). -/
def pairedLowB (aStar Z M₆ g : ℝ) : ℝ :=
  aStar + Z / 2 + pairedLowE M₆ g / 4

/-- Paired LOW inverse-square-root coefficient `L_2 = E / (2 a_0^2) + B^2 / (2 b_0^3)`
(`sections/acquisition.tex`, line 886). -/
def pairedLowL2 (aStar Z M₆ g a₀ b₀ : ℝ) : ℝ :=
  pairedLowE M₆ g / (2 * a₀ ^ 2) + pairedLowB aStar Z M₆ g ^ 2 / (2 * b₀ ^ 3)

/-- Monotonicity of the paired LOW triple `(L_0, L_H, L_2)` from an index floor `N > 2`
to any actual index `n ≥ N` (`sections/acquisition.tex`, lines 878–890). -/
theorem pairedLow_floor_mono
    {N n F_N F_n J_act J_u I_act I_u a_act aStar z_act Z M6_act M₆ g a₀ a_n b₀ b_n : ℝ}
    (hN2 : 2 < N) (hNn : N ≤ n)
    (hF : 0 ≤ F_n) (hFN : F_n ≤ F_N)
    (hJ0 : 0 ≤ J_act) (hJ : J_act ≤ J_u)
    (hI0 : 0 ≤ I_act) (hI : I_act ≤ I_u)
    (ha0 : 0 ≤ a_act) (ha : a_act ≤ aStar)
    (hz0 : 0 ≤ z_act) (hz : z_act ≤ Z)
    (hM6_0 : 0 ≤ M6_act) (hM6 : M6_act ≤ M₆)
    (hg0 : 0 ≤ g)
    (ha₀_pos : 0 < a₀) (ha_mono : a₀ ≤ a_n)
    (hb₀_pos : 0 < b₀) (hb_mono : b₀ ≤ b_n) :
    pairedLowL0 F_n J_act I_act a_act z_act g n ≤
        pairedLowL0 F_N J_u I_u aStar Z g N ∧
      pairedLowLH F_n I_act a_act z_act g n ≤
        pairedLowLH F_N I_u aStar Z g N ∧
      pairedLowL2 a_act z_act M6_act g a_n b_n ≤
        pairedLowL2 aStar Z M₆ g a₀ b₀ := by
  have hN1 : 0 < N - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hF_N0 : 0 ≤ F_N := hF.trans hFN
  have hI_u0 : 0 ≤ I_u := hI0.trans hI
  have haS0 : 0 ≤ aStar := ha0.trans ha
  have hZ0 : 0 ≤ Z := hz0.trans hz
  refine ⟨?_, ?_, ?_⟩
  · unfold pairedLowL0
    have h1 : F_n * J_act ≤ F_N * J_u := mul_le_mul hFN hJ hJ0 hF_N0
    have h2 : F_n * I_act / (n - 1) ≤ F_N * I_u / (N - 1) := by
      calc
        F_n * I_act / (n - 1) ≤ F_N * I_u / (n - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul hFN hI hI0 hF_N0) hn1.le
        _ ≤ F_N * I_u / (N - 1) :=
          div_le_div_of_nonneg_left (mul_nonneg hF_N0 hI_u0) hN1 (by linarith)
    have h3 : 35 * a_act * g ^ 3 / 48 + 35 * z_act * g ^ 2 / 24 ≤
        35 * aStar * g ^ 3 / 48 + 35 * Z * g ^ 2 / 24 := by
      have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
      have hg3 : 0 ≤ g ^ 3 := pow_nonneg hg0 3
      nlinarith
    have hprod := mul_le_mul h2 h3 (by positivity) (by positivity)
    linarith
  · unfold pairedLowLH
    have h1 : F_n * I_act ≤ F_N * I_u := mul_le_mul hFN hI hI0 hF_N0
    have h2 : 5 * z_act * g / (2 * (n - 1)) ≤ 5 * Z * g / (2 * (N - 1)) := by
      calc
        5 * z_act * g / (2 * (n - 1)) ≤ 5 * Z * g / (2 * (n - 1)) :=
          div_le_div_of_nonneg_right (by nlinarith) (by linarith)
        _ ≤ 5 * Z * g / (2 * (N - 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hprod := mul_le_mul h1 (add_le_add ha h2) (by positivity) (by positivity)
    linarith
  · unfold pairedLowL2
    have hE_nn : 0 ≤ pairedLowE M6_act g := by unfold pairedLowE; positivity
    have hE_le : pairedLowE M6_act g ≤ pairedLowE M₆ g := by
      unfold pairedLowE; linarith
    have hB_nn : 0 ≤ pairedLowB a_act z_act M6_act g := by
      unfold pairedLowB; linarith
    have hB_le : pairedLowB a_act z_act M6_act g ≤ pairedLowB aStar Z M₆ g := by
      unfold pairedLowB; linarith
    have hB_sq : pairedLowB a_act z_act M6_act g ^ 2 ≤ pairedLowB aStar Z M₆ g ^ 2 :=
      pow_le_pow_left₀ hB_nn hB_le 2
    have ha_n_pos : 0 < a_n := ha₀_pos.trans_le ha_mono
    have hb_n_pos : 0 < b_n := hb₀_pos.trans_le hb_mono
    have ha_pow : 2 * a₀ ^ 2 ≤ 2 * a_n ^ 2 := by
      nlinarith [pow_le_pow_left₀ ha₀_pos.le ha_mono 2]
    have hb_pow : 2 * b₀ ^ 3 ≤ 2 * b_n ^ 3 := by
      nlinarith [pow_le_pow_left₀ hb₀_pos.le hb_mono 3]
    have ht1 : pairedLowE M6_act g / (2 * a_n ^ 2) ≤ pairedLowE M₆ g / (2 * a₀ ^ 2) := by
      calc
        pairedLowE M6_act g / (2 * a_n ^ 2) ≤ pairedLowE M₆ g / (2 * a_n ^ 2) :=
          div_le_div_of_nonneg_right hE_le (by positivity)
        _ ≤ pairedLowE M₆ g / (2 * a₀ ^ 2) :=
          div_le_div_of_nonneg_left (hE_nn.trans hE_le) (by positivity) ha_pow
    have ht2 : pairedLowB a_act z_act M6_act g ^ 2 / (2 * b_n ^ 3) ≤
        pairedLowB aStar Z M₆ g ^ 2 / (2 * b₀ ^ 3) := by
      calc
        pairedLowB a_act z_act M6_act g ^ 2 / (2 * b_n ^ 3) ≤
            pairedLowB aStar Z M₆ g ^ 2 / (2 * b_n ^ 3) :=
          div_le_div_of_nonneg_right hB_sq (by positivity)
        _ ≤ pairedLowB aStar Z M₆ g ^ 2 / (2 * b₀ ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hb_pow
    linarith

/-- Linear Fourier remainder cap (`j:local:entry:remainder`, `sections/acquisition.tex`,
lines 533–536, via `C66`):
if `|E_n| ≤ (2 / π) * (L_0 + K_H + L_2 / √n + L_H |H|)` and `2 / π ≤ c_π`
(such as `c_π = 212 / 333` or `c_π = 16 / 25`), then for `0 < N ≤ n`,
`|E_n| ≤ c_π (L_0 + K_H + L_2 / √N) + c_π L_H |H|`. -/
theorem fourier_remainder_linear_cap {E_n L₀ K_H L₂ L_H H N n c_π : ℝ}
    (hEn : |E_n| ≤ (2 / Real.pi) * (L₀ + K_H + L₂ / Real.sqrt n + L_H * |H|))
    (hc_π : 2 / Real.pi ≤ c_π) (hN : 0 < N) (hNn : N ≤ n)
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H) :
    |E_n| ≤ c_π * (L₀ + K_H + L₂ / Real.sqrt N) + c_π * L_H * |H| := by
  have hc_pos : 0 ≤ c_π := (by positivity : 0 ≤ 2 / Real.pi).trans hc_π
  have hsqrt : Real.sqrt N ≤ Real.sqrt n := Real.sqrt_le_sqrt hNn
  have hdiv : L₂ / Real.sqrt n ≤ L₂ / Real.sqrt N :=
    div_le_div_of_nonneg_left hL₂ (Real.sqrt_pos.mpr hN) hsqrt
  have hsum_nn : 0 ≤ L₀ + K_H + L₂ / Real.sqrt n + L_H * |H| := by positivity
  calc
    |E_n| ≤ (2 / Real.pi) * (L₀ + K_H + L₂ / Real.sqrt n + L_H * |H|) := hEn
    _ ≤ c_π * (L₀ + K_H + L₂ / Real.sqrt n + L_H * |H|) :=
      mul_le_mul_of_nonneg_right hc_π hsum_nn
    _ ≤ c_π * (L₀ + K_H + L₂ / Real.sqrt N + L_H * |H|) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_pos
    _ = c_π * (L₀ + K_H + L₂ / Real.sqrt N) + c_π * L_H * |H| := by ring

/-! ## Sign-aware phase curvature (`j:local:re:sign-aware-price`), Four-Corner Feedback (`j:local:entry:corners`), and Sign License (`j:core:license`) -/

/-- Defect-derived lower bound `g_0(r) = 3.16 r - 3 - d` on `γ`
(`sections/acquisition.tex`, line 544). -/
def signAwareG0 (d r : ℝ) : ℝ :=
  (316 / 100 : ℝ) * r - 3 - d

/-- Exact sign-aware quadratic phase price `q_s(c, r) = c r + (1 / 2) min(φ_- g_0(r), (2 / 5) g_0(r))`
(`sections/acquisition.tex`, eq. 548). -/
def signAwareQs (φ_min d c r : ℝ) : ℝ :=
  c * r + (1 / 2 : ℝ) * min (φ_min * signAwareG0 d r) ((2 / 5 : ℝ) * signAwareG0 d r)

/-- Affine sign-aware quadratic phase price
`Q(c, r) = c r + (1 / 2) φ_- g_0(r) - (1 / 2) (2 / 5 - φ_-) (d - 4 / 25)_+`
(`sections/acquisition.tex`, eq. 549–550). -/
def signAwareQ (φ_min d c r : ℝ) : ℝ :=
  c * r + (1 / 2 : ℝ) * φ_min * signAwareG0 d r -
    (1 / 2 : ℝ) * (2 / 5 - φ_min) * max 0 (d - 4 / 25)

/-- **Sign-aware phase curvature inequality (`j:local:re:sign-aware-price`, eq. 547–550):**
for `φ ∈ [φ_-, 2 / 5]` (`0 ≤ φ_- ≤ 2 / 5`), `r ≥ 1`, and `γ ≥ g_0(r)`,
`Q(c, r) ≤ q_s(c, r) ≤ c r + (1 / 2) γ φ`. -/
theorem signAware_phase_price_chain {φ_min φ d c r γ : ℝ}
    (hφ0 : 0 ≤ φ_min) (hφ_low : φ_min ≤ φ) (hφ_up : φ ≤ 2 / 5)
    (hr1 : 1 ≤ r) (hγ : signAwareG0 d r ≤ γ) :
    signAwareQ φ_min d c r ≤ signAwareQs φ_min d c r ∧
      signAwareQs φ_min d c r ≤ c * r + (1 / 2 : ℝ) * γ * φ := by
  have hφ_nn : 0 ≤ φ := hφ0.trans hφ_low
  have hφ_gap : 0 ≤ 2 / 5 - φ_min := by linarith
  refine ⟨?_, ?_⟩
  · unfold signAwareQ signAwareQs
    rcases le_or_gt 0 (signAwareG0 d r) with hg0 | hg0
    · have hmin : min (φ_min * signAwareG0 d r) ((2 / 5 : ℝ) * signAwareG0 d r) =
          φ_min * signAwareG0 d r :=
        min_eq_left (mul_le_mul_of_nonneg_right (hφ_low.trans hφ_up) hg0)
      rw [hmin]
      have hmax : 0 ≤ (1 / 2 : ℝ) * (2 / 5 - φ_min) * max 0 (d - 4 / 25) := by positivity
      linarith
    · have hmin : min (φ_min * signAwareG0 d r) ((2 / 5 : ℝ) * signAwareG0 d r) =
          (2 / 5 : ℝ) * signAwareG0 d r :=
        min_eq_right (mul_le_mul_of_nonpos_right (hφ_low.trans hφ_up) hg0.le)
      rw [hmin]
      have hg0_low : -max 0 (d - 4 / 25) ≤ signAwareG0 d r := by
        unfold signAwareG0
        have hd_le : d - 4 / 25 ≤ max 0 (d - 4 / 25) := le_max_right _ _
        linarith
      have hmul : (2 / 5 - φ_min) * (-max 0 (d - 4 / 25)) ≤
          (2 / 5 - φ_min) * signAwareG0 d r :=
        mul_le_mul_of_nonneg_left hg0_low hφ_gap
      linarith
  · unfold signAwareQs
    have hlin : min (φ_min * signAwareG0 d r) ((2 / 5 : ℝ) * signAwareG0 d r) ≤
        φ * signAwareG0 d r := by
      rcases le_or_gt 0 (signAwareG0 d r) with hg0 | hg0
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hφ_low hg0)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hφ_up hg0.le)
    have hγφ : φ * signAwareG0 d r ≤ γ * φ := by nlinarith
    linarith

/-- Bilinear corner maximum `B(c) = max_{k ∈ {k_l, k_u}, u ∈ {u_l, u_u}, ψ ∈ {φ_-, 2/5}} |c k + ψ u|`
in Lemma `j:local:entry:corners` (`sections/acquisition.tex`, line 566). -/
def fourCornerB (k_l k_u u_l u_u φ_min c : ℝ) : ℝ :=
  max
    (max (max |c * k_l + φ_min * u_l| |c * k_l + (2 / 5 : ℝ) * u_l|)
      (max |c * k_l + φ_min * u_u| |c * k_l + (2 / 5 : ℝ) * u_u|))
    (max (max |c * k_u + φ_min * u_l| |c * k_u + (2 / 5 : ℝ) * u_l|)
      (max |c * k_u + φ_min * u_u| |c * k_u + (2 / 5 : ℝ) * u_u|))

/-- Proof that `|c K_1 + φ U| ≤ B(c)` across `K_1 ∈ [k_l, k_u]`, `U ∈ [u_l, u_u]`,
and `φ ∈ [φ_-, 2 / 5]` for `c ≥ 0` and `φ_- ≥ 0`. -/
theorem abs_linear_term_le_fourCornerB {k_l K₁ k_u u_l U u_u φ_min φ c : ℝ}
    (hc : 0 ≤ c) (hφ0 : 0 ≤ φ_min)
    (hk_l : k_l ≤ K₁) (hk_u : K₁ ≤ k_u)
    (hu_l : u_l ≤ U) (hu_u : U ≤ u_u)
    (hφ_l : φ_min ≤ φ) (hφ_u : φ ≤ 2 / 5) :
    |c * K₁ + φ * U| ≤ fourCornerB k_l k_u u_l u_u φ_min c := by
  have hφ_nn : 0 ≤ φ := hφ0.trans hφ_l
  have hpsi : ∀ v : ℝ, |c * K₁ + φ * v| ≤
      max |c * K₁ + φ_min * v| |c * K₁ + (2 / 5 : ℝ) * v| := by
    intro v
    rw [abs_le]
    rcases le_or_gt 0 v with hv | hv
    · have hlow : c * K₁ + φ_min * v ≤ c * K₁ + φ * v := by nlinarith
      have hhigh : c * K₁ + φ * v ≤ c * K₁ + (2 / 5 : ℝ) * v := by nlinarith
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlow),
        hhigh.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    · have hlow : c * K₁ + (2 / 5 : ℝ) * v ≤ c * K₁ + φ * v := by nlinarith
      have hhigh : c * K₁ + φ * v ≤ c * K₁ + φ_min * v := by nlinarith
      exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans hlow),
        hhigh.trans ((le_abs_self _).trans (le_max_left _ _))⟩
  have hu_step : |c * K₁ + φ * U| ≤
      max (max |c * K₁ + φ_min * u_l| |c * K₁ + (2 / 5 : ℝ) * u_l|)
        (max |c * K₁ + φ_min * u_u| |c * K₁ + (2 / 5 : ℝ) * u_u|) := by
    have hU_abs : |c * K₁ + φ * U| ≤ max |c * K₁ + φ * u_l| |c * K₁ + φ * u_u| := by
      rw [abs_le]
      have hlow : c * K₁ + φ * u_l ≤ c * K₁ + φ * U := by nlinarith
      have hhigh : c * K₁ + φ * U ≤ c * K₁ + φ * u_u := by nlinarith
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlow),
        hhigh.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact hU_abs.trans (max_le_max (hpsi u_l) (hpsi u_u))
  have hk_step : ∀ ψ u : ℝ,
      |c * K₁ + ψ * u| ≤ max |c * k_l + ψ * u| |c * k_u + ψ * u| := by
    intro ψ u
    rw [abs_le]
    have hlow : c * k_l + ψ * u ≤ c * K₁ + ψ * u := by nlinarith
    have hhigh : c * K₁ + ψ * u ≤ c * k_u + ψ * u := by nlinarith
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlow),
      hhigh.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  unfold fourCornerB
  refine hu_step.trans (max_le ?_ ?_)
  · refine max_le ?_ ?_
    · exact (hk_step φ_min u_l).trans
        (max_le_max ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (hk_step (2 / 5) u_l).trans
        (max_le_max ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_left _ _)))
  · refine max_le ?_ ?_
    · exact (hk_step φ_min u_u).trans
        (max_le_max ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hk_step (2 / 5) u_u).trans
        (max_le_max ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans (le_max_right _ _)))

/-- Convexity of `c ↦ B(c)` on `ℝ`: each of the 8 branches `c ↦ |c k + ψ u|` is convex. -/
theorem fourCornerB_seg_le {k_l k_u u_l u_u φ_min c₀ c₁ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fourCornerB k_l k_u u_l u_u φ_min ((1 - t) * c₀ + t * c₁) ≤
      (1 - t) * fourCornerB k_l k_u u_l u_u φ_min c₀ +
        t * fourCornerB k_l k_u u_l u_u φ_min c₁ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hbranch : ∀ k w B₀ B₁ : ℝ,
      |c₀ * k + w| ≤ B₀ → |c₁ * k + w| ≤ B₁ →
      |((1 - t) * c₀ + t * c₁) * k + w| ≤ (1 - t) * B₀ + t * B₁ := by
    intro k w B₀ B₁ h₀ h₁
    have hid : ((1 - t) * c₀ + t * c₁) * k + w =
        (1 - t) * (c₀ * k + w) + t * (c₁ * k + w) := by ring
    rw [hid]
    calc
      |(1 - t) * (c₀ * k + w) + t * (c₁ * k + w)| ≤
          |(1 - t) * (c₀ * k + w)| + |t * (c₁ * k + w)| := abs_add_le _ _
      _ = (1 - t) * |c₀ * k + w| + t * |c₁ * k + w| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
      _ ≤ (1 - t) * B₀ + t * B₁ :=
          add_le_add (mul_le_mul_of_nonneg_left h₀ h1t) (mul_le_mul_of_nonneg_left h₁ ht0)
  set B₀ := fourCornerB k_l k_u u_l u_u φ_min c₀
  set B₁ := fourCornerB k_l k_u u_l u_u φ_min c₁
  unfold fourCornerB
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact hbranch _ _ B₀ B₁
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · exact hbranch _ _ B₀ B₁
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · exact hbranch _ _ B₀ B₁
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  · exact hbranch _ _ B₀ B₁
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  · exact hbranch _ _ B₀ B₁
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  · exact hbranch _ _ B₀ B₁
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  · exact hbranch _ _ B₀ B₁
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact hbranch _ _ B₀ B₁
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- Concavity in `r` of `q_s(c, r)` along `[r_0, r_1]`. -/
theorem signAwareQs_concave_r (φ_min d c r₀ r₁ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * signAwareQs φ_min d c r₀ + t * signAwareQs φ_min d c r₁ ≤
      signAwareQs φ_min d c ((1 - t) * r₀ + t * r₁) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hg0_aff : signAwareG0 d ((1 - t) * r₀ + t * r₁) =
      (1 - t) * signAwareG0 d r₀ + t * signAwareG0 d r₁ := by
    unfold signAwareG0; ring
  unfold signAwareQs
  rw [hg0_aff]
  have hmin1 :
      (1 - t) * min (φ_min * signAwareG0 d r₀) ((2 / 5 : ℝ) * signAwareG0 d r₀) +
        t * min (φ_min * signAwareG0 d r₁) ((2 / 5 : ℝ) * signAwareG0 d r₁) ≤
      φ_min * ((1 - t) * signAwareG0 d r₀ + t * signAwareG0 d r₁) := by
    have h0 := mul_le_mul_of_nonneg_left (min_le_left (φ_min * signAwareG0 d r₀)
      ((2 / 5 : ℝ) * signAwareG0 d r₀)) h1t
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (φ_min * signAwareG0 d r₁)
      ((2 / 5 : ℝ) * signAwareG0 d r₁)) ht0
    linarith
  have hmin2 :
      (1 - t) * min (φ_min * signAwareG0 d r₀) ((2 / 5 : ℝ) * signAwareG0 d r₀) +
        t * min (φ_min * signAwareG0 d r₁) ((2 / 5 : ℝ) * signAwareG0 d r₁) ≤
      (2 / 5 : ℝ) * ((1 - t) * signAwareG0 d r₀ + t * signAwareG0 d r₁) := by
    have h0 := mul_le_mul_of_nonneg_left (min_le_right (φ_min * signAwareG0 d r₀)
      ((2 / 5 : ℝ) * signAwareG0 d r₀)) h1t
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (φ_min * signAwareG0 d r₁)
      ((2 / 5 : ℝ) * signAwareG0 d r₁)) ht0
    linarith
  have hmin := le_min hmin1 hmin2
  linarith

/-- Exact affinity in `r` of `Q(c, r)`. -/
theorem signAwareQ_affine_r (φ_min d c r₀ r₁ t : ℝ) :
    signAwareQ φ_min d c ((1 - t) * r₀ + t * r₁) =
      (1 - t) * signAwareQ φ_min d c r₀ + t * signAwareQ φ_min d c r₁ := by
  unfold signAwareQ signAwareG0
  ring

/-- Exact affinity in `c` of both `q_s(c, r)` and `Q(c, r)`. -/
theorem signAwareQs_affine_c (φ_min d c₀ c₁ r t : ℝ) :
    signAwareQs φ_min d ((1 - t) * c₀ + t * c₁) r =
      (1 - t) * signAwareQs φ_min d c₀ r + t * signAwareQs φ_min d c₁ r := by
  unfold signAwareQs
  ring

theorem signAwareQ_affine_c (φ_min d c₀ c₁ r t : ℝ) :
    signAwareQ φ_min d ((1 - t) * c₀ + t * c₁) r =
      (1 - t) * signAwareQ φ_min d c₀ r + t * signAwareQ φ_min d c₁ r := by
  unfold signAwareQ
  ring

/-- **Lemma `j:local:entry:corners` (`j:local:entry:four-corners`, `sections/acquisition.tex`,
lines 556–575):**
for any cell envelope `K_F + c A(r) + (B(c) + s_F) |H| - Q̃(c, r) H^2` where `A` is convex on
`[r_0, r_1]`, `B` is convex on `[c_0, c_1]`, `Q̃` is affine in `c` and concave in `r`, `0 < c_0`,
and `Q̃ > 0` at all four corners `{c_0, c_1} × {r_0, r_1}`, the envelope is bounded across the
entire cell `[c_0, c_1] × [r_0, r_1]` and for all `H ∈ ℝ` first by its four-corner maximum before
square completion and then by `max_{(c, r)} (K_F + c A(r) + (B(c) + s_F)^2 / (4 Q̃(c, r)))`. -/
theorem fourCorner_feedback_before_square_completion
    {A B : ℝ → ℝ} {Qtilde : ℝ → ℝ → ℝ}
    {K_F s_F c₀ c c₁ r₀ r r₁ H : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀ : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hr₀ : r₀ ≤ r) (hr₁ : r ≤ r₁)
    (hA_conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      A ((1 - t) * r₀ + t * r₁) ≤ (1 - t) * A r₀ + t * A r₁)
    (hB_conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      B ((1 - t) * c₀ + t * c₁) ≤ (1 - t) * B c₀ + t * B c₁)
    (hQ_aff_c : ∀ r' t : ℝ,
      Qtilde ((1 - t) * c₀ + t * c₁) r' = (1 - t) * Qtilde c₀ r' + t * Qtilde c₁ r')
    (hQ_conc_r : ∀ c' t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * Qtilde c' r₀ + t * Qtilde c' r₁ ≤ Qtilde c' ((1 - t) * r₀ + t * r₁))
    (hQ00 : 0 < Qtilde c₀ r₀) (hQ01 : 0 < Qtilde c₀ r₁)
    (hQ10 : 0 < Qtilde c₁ r₀) (hQ11 : 0 < Qtilde c₁ r₁) :
    let val := fun c' r' => K_F + c' * A r' + (B c' + s_F) * |H| - Qtilde c' r' * H ^ 2
    let sqCap := fun c' r' => K_F + c' * A r' + (B c' + s_F) ^ 2 / (4 * Qtilde c' r')
    val c r ≤ max (max (val c₀ r₀) (val c₀ r₁)) (max (val c₁ r₀) (val c₁ r₁)) ∧
      max (max (val c₀ r₀) (val c₀ r₁)) (max (val c₁ r₀) (val c₁ r₁)) ≤
        max (max (sqCap c₀ r₀) (sqCap c₀ r₁)) (max (sqCap c₁ r₀) (sqCap c₁ r₁)) := by
  dsimp only
  set val := fun c' r' => K_F + c' * A r' + (B c' + s_F) * |H| - Qtilde c' r' * H ^ 2
  set sqCap := fun c' r' => K_F + c' * A r' + (B c' + s_F) ^ 2 / (4 * Qtilde c' r')
  have hc_pos : 0 < c := hc₀_pos.trans_le hc₀
  have hr_step : ∀ c' : ℝ, 0 < c' → val c' r ≤ max (val c' r₀) (val c' r₁) := by
    intro c' hc'
    rcases eq_or_lt_of_le (hr₀.trans hr₁) with hreq | hrlt
    · have hrr : r = r₀ := by linarith
      rw [hrr]; exact le_max_left _ _
    · set t := (r - r₀) / (r₁ - r₀)
      have hden : 0 < r₁ - r₀ := sub_pos.mpr hrlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr₀) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hr_comb : (1 - t) * r₀ + t * r₁ = r := by
        dsimp [t]; field_simp [hden.ne']; ring
      have hA := hA_conv t ht0 ht1
      have hQ := hQ_conc_r c' t ht0 ht1
      rw [hr_comb] at hA hQ
      have hcA : c' * A r ≤ c' * ((1 - t) * A r₀ + t * A r₁) :=
        mul_le_mul_of_nonneg_left hA hc'.le
      have hQH : ((1 - t) * Qtilde c' r₀ + t * Qtilde c' r₁) * H ^ 2 ≤ Qtilde c' r * H ^ 2 :=
        mul_le_mul_of_nonneg_right hQ (sq_nonneg H)
      set m := max (val c' r₀) (val c' r₁)
      have hv0 : val c' r₀ ≤ m := le_max_left _ _
      have hv1 : val c' r₁ ≤ m := le_max_right _ _
      have hcomb : val c' r ≤ (1 - t) * val c' r₀ + t * val c' r₁ := by
        dsimp [val]; linarith
      have hm_comb : (1 - t) * val c' r₀ + t * val c' r₁ ≤ m := by
        calc
          (1 - t) * val c' r₀ + t * val c' r₁ ≤ (1 - t) * m + t * m :=
            add_le_add (mul_le_mul_of_nonneg_left hv0 h1t) (mul_le_mul_of_nonneg_left hv1 ht0)
          _ = m := by ring
      exact hcomb.trans hm_comb
  have hc_step : ∀ r' : ℝ, val c r' ≤ max (val c₀ r') (val c₁ r') := by
    intro r'
    rcases eq_or_lt_of_le (hc₀.trans hc₁) with hceq | hclt
    · have hcc : c = c₀ := by linarith
      rw [hcc]; exact le_max_left _ _
    · set t := (c - c₀) / (c₁ - c₀)
      have hden : 0 < c₁ - c₀ := sub_pos.mpr hclt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc₀) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hc_comb : (1 - t) * c₀ + t * c₁ = c := by
        dsimp [t]; field_simp [hden.ne']; ring
      have hB := hB_conv t ht0 ht1
      have hQ := hQ_aff_c r' t
      rw [hc_comb] at hB hQ
      have hBH : (B c + s_F) * |H| ≤ (((1 - t) * B c₀ + t * B c₁) + s_F) * |H| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg H)
      set m := max (val c₀ r') (val c₁ r')
      have hv0 : val c₀ r' ≤ m := le_max_left _ _
      have hv1 : val c₁ r' ≤ m := le_max_right _ _
      have hcomb : val c r' ≤ (1 - t) * val c₀ r' + t * val c₁ r' := by
        have hcA : c * A r' = ((1 - t) * c₀ + t * c₁) * A r' := by rw [hc_comb]
        dsimp [val]
        rw [hQ, hcA]
        linarith
      have hm_comb : (1 - t) * val c₀ r' + t * val c₁ r' ≤ m := by
        calc
          (1 - t) * val c₀ r' + t * val c₁ r' ≤ (1 - t) * m + t * m :=
            add_le_add (mul_le_mul_of_nonneg_left hv0 h1t) (mul_le_mul_of_nonneg_left hv1 ht0)
          _ = m := by ring
      exact hcomb.trans hm_comb
  have hpart1 : val c r ≤
      max (max (val c₀ r₀) (val c₀ r₁)) (max (val c₁ r₀) (val c₁ r₁)) := by
    have h1 : val c r ≤ max (val c r₀) (val c r₁) := hr_step c hc_pos
    have h2 : max (val c r₀) (val c r₁) ≤
        max (max (val c₀ r₀) (val c₁ r₀)) (max (val c₀ r₁) (val c₁ r₁)) :=
      max_le_max (hc_step r₀) (hc_step r₁)
    refine h1.trans (h2.trans ?_)
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hcsq : ∀ c' r' : ℝ, 0 < Qtilde c' r' → val c' r' ≤ sqCap c' r' := by
    intro c' r' hQpos
    dsimp [val, sqCap]
    have hid :
        (B c' + s_F) ^ 2 / (4 * Qtilde c' r') -
          ((B c' + s_F) * |H| - Qtilde c' r' * H ^ 2) =
          Qtilde c' r' * (|H| - (B c' + s_F) / (2 * Qtilde c' r')) ^ 2 := by
      have hHsq : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
      rw [hHsq]
      field_simp [hQpos.ne']
      ring
    have hnn : 0 ≤ Qtilde c' r' * (|H| - (B c' + s_F) / (2 * Qtilde c' r')) ^ 2 := by
      positivity
    linarith
  exact ⟨hpart1, max_le_max (max_le_max (hcsq c₀ r₀ hQ00) (hcsq c₀ r₁ hQ01))
    (max_le_max (hcsq c₁ r₀ hQ10) (hcsq c₁ r₁ hQ11))⟩

/-- **Corollary `j:core:license` and feedback values (`j:local:entry:feedback-values`,
`sections/core.tex` lines 378–391 and `sections/acquisition.tex` lines 173–180, 576–583):**
if the conservation remainder satisfies
`R_C = n (C - C_E) ρ + n C_E ρ (1 - e^{-w}) + n φ(0) e^{-w} D / 6 + n^{3/2} L`
with `C ≥ C_E`, `ρ ≥ 1`, `w ≥ 0`, `D ≥ 0`, `L ≥ 0`, `n ≥ N > 0`, and `R_C < T ≤ (2 / 5) N`,
then:
1. `0 < C_E ρ - φ(0) D / 6` (sign license `γ + 3 J > 0`);
2. `n (C - C_E) ρ + n φ(0) D / 6 + n^{3/2} L ≤ R_C` (`j:core:phase-price`);
3. `D < 15000 T / (997 N)` and `n D < 15000 T / 997` (`j:local:entry:feedback-values`(1));
4. `φ(0) e^{-w} > (997 / 2500) * (1 - 5 T / (2 N))` (`j:local:entry:feedback-values`(2));
5. `(R_C / ρ < V → C < C_E + V / N)` (`j:local:entry:feedback-values`(3)). -/
theorem sign_license_and_feedback_values
    {C ρ w D L R_C T N n V : ℝ}
    (hcons : R_C =
      n * (C - esseenConstant) * ρ +
        n * esseenConstant * ρ * (1 - Real.exp (-w)) +
        n * gaussianPDFReal 0 1 0 * Real.exp (-w) * D / 6 +
        n ^ (3 / 2 : ℝ) * L)
    (hC : esseenConstant ≤ C) (hρ : 1 ≤ ρ) (hw : 0 ≤ w)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hN : 0 < N) (hNn : N ≤ n)
    (hRC_T : R_C < T) (hT_N : T ≤ (2 / 5 : ℝ) * N) :
    0 < esseenConstant * ρ - gaussianPDFReal 0 1 0 * D / 6 ∧
      n * (C - esseenConstant) * ρ + n * gaussianPDFReal 0 1 0 * D / 6 +
          n ^ (3 / 2 : ℝ) * L ≤ R_C ∧
      n * D < 15000 * T / 997 ∧
      D < 15000 * T / (997 * N) ∧
      (997 / 2500 : ℝ) * (1 - 5 * T / (2 * N)) <
          gaussianPDFReal 0 1 0 * Real.exp (-w) ∧
      (R_C / ρ < V → C < esseenConstant + V / N) := by
  have hn : 0 < n := hN.trans_le hNn
  have hexp_pos : 0 < Real.exp (-w) := Real.exp_pos (-w)
  have hexp_le1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1m_exp : 0 ≤ 1 - Real.exp (-w) := sub_nonneg.mpr hexp_le1
  have hCE_gt : (2 / 5 : ℝ) < esseenConstant := by
    have h : (2 / 5 : ℝ) < 4097 / 10000 := by norm_num
    linarith [certConstCE_lower]
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 5) (hCE_gt.le.trans hC)
  have hphi0_nn : 0 ≤ gaussianPDFReal 0 1 0 := gaussianPDFReal_nonneg 0 1 0
  have hRC_lt_nCρ : R_C < n * C * ρ := by
    have h1 : T ≤ (2 / 5 : ℝ) * n := by nlinarith
    have h2 : (2 / 5 : ℝ) * n < n * esseenConstant :=
      mul_lt_mul_of_pos_left hCE_gt hn |> fun h' => by linarith
    have h3 : n * esseenConstant ≤ n * C * ρ := by
      calc
        n * esseenConstant ≤ n * C := mul_le_mul_of_nonneg_left hC hn.le
        _ = n * C * 1 := (mul_one _).symm
        _ ≤ n * C * ρ := mul_le_mul_of_nonneg_left hρ (by positivity)
    linarith
  have hn32_L : 0 ≤ n ^ (3 / 2 : ℝ) * L := by positivity
  have hregroup :
      R_C + n * Real.exp (-w) * (esseenConstant * ρ - gaussianPDFReal 0 1 0 * D / 6) =
        n * C * ρ + n ^ (3 / 2 : ℝ) * L := by
    rw [hcons]; ring
  have hM_pos : 0 < esseenConstant * ρ - gaussianPDFReal 0 1 0 * D / 6 := by
    have hprod_pos :
        0 < n * Real.exp (-w) * (esseenConstant * ρ - gaussianPDFReal 0 1 0 * D / 6) := by
      linarith
    have hn_exp : 0 < n * Real.exp (-w) := mul_pos hn hexp_pos
    exact (mul_pos_iff_of_pos_left hn_exp).mp hprod_pos
  have hphase_price :
      n * (C - esseenConstant) * ρ + n * gaussianPDFReal 0 1 0 * D / 6 +
        n ^ (3 / 2 : ℝ) * L ≤ R_C := by
    have hid :
        R_C - (n * (C - esseenConstant) * ρ + n * gaussianPDFReal 0 1 0 * D / 6 +
            n ^ (3 / 2 : ℝ) * L) =
          n * (1 - Real.exp (-w)) * (esseenConstant * ρ - gaussianPDFReal 0 1 0 * D / 6) := by
      rw [hcons]; ring
    have hrem : 0 ≤
        n * (1 - Real.exp (-w)) * (esseenConstant * ρ - gaussianPDFReal 0 1 0 * D / 6) :=
      mul_nonneg (mul_nonneg hn.le h1m_exp) hM_pos.le
    linarith
  have he_nn : 0 ≤ n * (C - esseenConstant) * ρ :=
    mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr hC)) (by linarith)
  have hnD_lt : n * D < 15000 * T / 997 := by
    have hkap := certConstKappa_lower
    have h1 : n * (997 / 15000 : ℝ) * D ≤ n * (gaussianPDFReal 0 1 0 / 6) * D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkap.le hn.le) hD
    have h2 : n * (gaussianPDFReal 0 1 0 / 6) * D ≤ R_C := by linarith
    linarith
  have hD_lt : D < 15000 * T / (997 * N) := by
    have hND : N * D ≤ n * D := mul_le_mul_of_nonneg_right hNn hD
    have hND_lt : N * D < 15000 * T / 997 := hND.trans_lt hnD_lt
    rw [lt_div_iff₀ (by positivity : 0 < 997 * N)]
    linarith
  have hphi_gt :
      (997 / 2500 : ℝ) * (1 - 5 * T / (2 * N)) <
        gaussianPDFReal 0 1 0 * Real.exp (-w) := by
    have hphi0_pos : 0 < gaussianPDFReal 0 1 0 :=
      lt_trans (by norm_num : (0 : ℝ) < 997 / 2500) phi0_gt_997_div_2500
    have hterm_le_RC : n * esseenConstant * ρ * (1 - Real.exp (-w)) ≤ R_C := by
      have hd_term : 0 ≤ n * gaussianPDFReal 0 1 0 * Real.exp (-w) * D / 6 := by positivity
      linarith [hcons]
    have hT_pos : 0 < T := by
      have hRC_nn : 0 ≤ R_C := by
        have hCE_nn : 0 ≤ esseenConstant :=
          (lt_trans (by norm_num : (0 : ℝ) < 2 / 5) hCE_gt).le
        have ht2 : 0 ≤ n * esseenConstant * ρ * (1 - Real.exp (-w)) :=
          mul_nonneg (mul_nonneg (mul_nonneg hn.le hCE_nn) (by linarith)) h1m_exp
        have ht3 : 0 ≤ n * gaussianPDFReal 0 1 0 * Real.exp (-w) * D / 6 := by positivity
        linarith [hcons]
      exact hRC_nn.trans_lt hRC_T
    have hexp_floor : 1 - 5 * T / (2 * N) < Real.exp (-w) := by
      rcases eq_or_lt_of_le h1m_exp with hzero | hpos
      · have hexp1 : Real.exp (-w) = 1 := by linarith
        rw [hexp1]
        have hpos_div : 0 < 5 * T / (2 * N) := by positivity
        linarith
      · have hstrict : (2 / 5 : ℝ) * n * (1 - Real.exp (-w)) < T := by
          have hce_rho : (2 / 5 : ℝ) < esseenConstant * ρ := by nlinarith
          have hmul : (2 / 5 : ℝ) * n * (1 - Real.exp (-w)) <
              n * esseenConstant * ρ * (1 - Real.exp (-w)) := by
            have hn_pos_fac : 0 < n * (1 - Real.exp (-w)) := mul_pos hn hpos
            nlinarith
          exact hmul.trans (hterm_le_RC.trans_lt hRC_T)
        have h1m_lt_n : 1 - Real.exp (-w) < 5 * T / (2 * n) := by
          rw [lt_div_iff₀ (by positivity : 0 < 2 * n)]
          linarith
        have h5T_mono : 5 * T / (2 * n) ≤ 5 * T / (2 * N) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        linarith
    have hfloor_nn : 0 ≤ 1 - 5 * T / (2 * N) := by
      have hdiv : 5 * T / (2 * N) ≤ 1 := by
        rw [div_le_one (by positivity : 0 < 2 * N)]
        linarith
      linarith
    rcases eq_or_lt_of_le hfloor_nn with hf0 | hf_pos
    · rw [← hf0, mul_zero]
      exact mul_pos hphi0_pos hexp_pos
    · calc
        (997 / 2500 : ℝ) * (1 - 5 * T / (2 * N)) <
            gaussianPDFReal 0 1 0 * (1 - 5 * T / (2 * N)) :=
          mul_lt_mul_of_pos_right phi0_gt_997_div_2500 hf_pos
        _ < gaussianPDFReal 0 1 0 * Real.exp (-w) :=
          mul_lt_mul_of_pos_left hexp_floor hphi0_pos
  have hC_cap : R_C / ρ < V → C < esseenConstant + V / N := by
    intro hV
    have hρ_pos : 0 < ρ := by linarith
    have hRC_nn : 0 ≤ R_C := by
      have hd_term : 0 ≤ n * gaussianPDFReal 0 1 0 * D / 6 := by positivity
      linarith [hphase_price]
    have hV_pos : 0 < V := (div_nonneg hRC_nn hρ_pos.le).trans_lt hV
    have hRC_lt_Vρ : R_C < V * ρ := (div_lt_iff₀ hρ_pos).mp hV
    have hn_e_lt : n * (C - esseenConstant) * ρ < V * ρ := by
      have hd_term : 0 ≤ n * gaussianPDFReal 0 1 0 * D / 6 := by positivity
      linarith [hphase_price]
    have hne_lt_V : n * (C - esseenConstant) < V :=
      lt_of_mul_lt_mul_right hn_e_lt hρ_pos.le
    have he_lt_Vn : C - esseenConstant < V / n := (lt_div_iff₀ hn).mpr (by linarith)
    have hVn_VN : V / n ≤ V / N := div_le_div_of_nonneg_left hV_pos.le hN hNn
    linarith
  exact ⟨hM_pos, hphase_price, hnD_lt, hD_lt, hphi_gt, hC_cap⟩

/-! ## Theorem `j:local:transfer`(i)–(iii): Scalar floor-transfer exports -/

/-- **Theorem `j:local:transfer`(i) (Threshold cap, `sections/acquisition.tex`, lines 628–637):**
if `c_n > 0` and at least one branch `j ∈ s` satisfies `0 ≤ c_n (A_j + F_j |H| - Q_j H^2)` with
`Q_j > 0`, and `r_j ≥ 0` satisfies `r_j ≥ max(0, (F_j + u_j) / (2 Q_j))` for some
`u_j ≥ √(F_j^2 + 4 Q_j A_j)` whenever `F_j^2 + 4 Q_j A_j ≥ 0`, then `|H| ≤ s.sup' hs r`. -/
theorem transfer_threshold_cap {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {A F Q r : ι → ℝ} {c_n H : ℝ}
    (hcn : 0 < c_n)
    (hQ : ∀ j ∈ s, 0 < Q j)
    (hfeas : ∃ j ∈ s, 0 ≤ c_n * (A j + F j * |H| - Q j * H ^ 2))
    (hr_root : ∀ j ∈ s,
      0 ≤ F j ^ 2 + 4 * Q j * A j →
        ∃ u_j : ℝ, Real.sqrt (F j ^ 2 + 4 * Q j * A j) ≤ u_j ∧
          max 0 ((F j + u_j) / (2 * Q j)) ≤ r j) :
    |H| ≤ s.sup' hs r := by
  obtain ⟨j, hj, hj_nn⟩ := hfeas
  have hQj : 0 < Q j := hQ j hj
  have hquad_nn : 0 ≤ A j + F j * |H| - Q j * |H| ^ 2 := by
    rw [sq_abs]
    exact nonneg_of_mul_nonneg_right hj_nn hcn
  have hsq_le : (2 * Q j * |H| - F j) ^ 2 ≤ F j ^ 2 + 4 * Q j * A j := by
    have hid : (F j ^ 2 + 4 * Q j * A j) - (2 * Q j * |H| - F j) ^ 2 =
        4 * Q j * (A j + F j * |H| - Q j * |H| ^ 2) := by ring
    have hprod : 0 ≤ 4 * Q j * (A j + F j * |H| - Q j * |H| ^ 2) := by positivity
    linarith
  have hdisc_nn : 0 ≤ F j ^ 2 + 4 * Q j * A j := (sq_nonneg _).trans hsq_le
  obtain ⟨u_j, hu_j, hr_j⟩ := hr_root j hj hdisc_nn
  have hlin_le : 2 * Q j * |H| - F j ≤ Real.sqrt (F j ^ 2 + 4 * Q j * A j) := by
    rcases le_or_gt (2 * Q j * |H| - F j) 0 with hle | hgt
    · exact hle.trans (Real.sqrt_nonneg _)
    · have hsq_sqrt : Real.sqrt (F j ^ 2 + 4 * Q j * A j) ^ 2 = F j ^ 2 + 4 * Q j * A j :=
        Real.sq_sqrt hdisc_nn
      nlinarith [Real.sqrt_nonneg (F j ^ 2 + 4 * Q j * A j)]
  have hH_le_rj : |H| ≤ r j := by
    have hdiv : |H| ≤ (F j + u_j) / (2 * Q j) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Q j)]
      linarith
    exact hdiv.trans ((le_max_right _ _).trans hr_j)
  exact hH_le_rj.trans (Finset.le_sup' r hj)

/-- **Theorem `j:local:transfer`(ii) (Joint resource plane, `sections/acquisition.tex`,
lines 639–647 and 713–720):**
under the weighted floor invariant `n D ≤ N d` (`0 < N ≤ n`) and `b, g, d_in ≥ 0`,
`D ≥ b + g d_in + (N / n) h_N lam_n` implies `b + g d_in + h_N lam_n ≤ d`. -/
theorem transfer_joint_resource_plane
    {N n D d b g d_in h_N lam_n : ℝ}
    (hN : 0 < N) (hNn : N ≤ n)
    (hinv : n * D ≤ N * d)
    (hb : 0 ≤ b) (hg : 0 ≤ g) (hdin : 0 ≤ d_in)
    (hD : b + g * d_in + (N / n) * h_N * lam_n ≤ D) :
    b + g * d_in + h_N * lam_n ≤ d := by
  have hn : 0 < n := hN.trans_le hNn
  have hmul : n * (b + g * d_in + (N / n) * h_N * lam_n) ≤ n * D :=
    mul_le_mul_of_nonneg_left hD hn.le
  have hexpand : n * (b + g * d_in + (N / n) * h_N * lam_n) =
      n * (b + g * d_in) + N * (h_N * lam_n) := by
    field_simp [hn.ne']
  have hbg_nn : 0 ≤ b + g * d_in := by positivity
  have hN_le_n : N * (b + g * d_in) ≤ n * (b + g * d_in) :=
    mul_le_mul_of_nonneg_right hNn hbg_nn
  have hN_tot : N * (b + g * d_in + h_N * lam_n) ≤ N * d := by linarith
  exact le_of_mul_le_mul_left hN_tot hN

/-- **Theorem `j:local:transfer`(iii) (Variance contraction, `sections/acquisition.tex`,
lines 649–660 and 721–734):**
for `0 < N ≤ n`, `d_0, L, v_l, B > 0`, `p_q ≥ v_l`, `s ≥ 0`, `lam_n = n s`, `s ≤ B δ`,
and `δ / d_0 + lam_n / L ≤ 1`, the conditional variance share `θ_n = lam_n / (n p_q + lam_n)`
satisfies `θ_n ≤ (1 + N v_l / L + v_l / (B d_0))⁻¹`. -/
theorem transfer_variance_contraction
    {N n d₀ L v_l p_q B s δ lam_n : ℝ}
    (hN : 0 < N) (hNn : N ≤ n)
    (hd₀ : 0 < d₀) (hL : 0 < L) (hvl : 0 < v_l) (hB : 0 < B)
    (hpq : v_l ≤ p_q) (hs : 0 ≤ s)
    (hlam : lam_n = n * s) (hsB : s ≤ B * δ)
    (hplane : δ / d₀ + lam_n / L ≤ 1) :
    lam_n / (n * p_q + lam_n) ≤ (1 + N * v_l / L + v_l / (B * d₀))⁻¹ := by
  have hn : 0 < n := hN.trans_le hNn
  have hlam_nn : 0 ≤ lam_n := by rw [hlam]; positivity
  have hrhs_den : 0 < 1 + N * v_l / L + v_l / (B * d₀) := by positivity
  rcases eq_or_lt_of_le hs with rfl | _
  · simp only [hlam, mul_zero, zero_div]
    positivity
  · have hδ_low : lam_n / (n * B) ≤ δ := by
      rw [hlam]
      have hid : n * s / (n * B) = s / B := by field_simp [hn.ne', hB.ne']
      rw [hid, div_le_iff₀ hB]
      linarith
    have hcomb1 : lam_n / (n * B * d₀) + lam_n / L ≤ 1 := by
      have hdiv : lam_n / (n * B * d₀) ≤ δ / d₀ := by
        have hid : lam_n / (n * B * d₀) = (lam_n / (n * B)) / d₀ := by ring
        rw [hid]
        exact div_le_div_of_nonneg_right hδ_low hd₀.le
      linarith
    have hmul_nvl : lam_n * (n * v_l / L + v_l / (B * d₀)) ≤ n * v_l := by
      have hid : n * v_l * (lam_n / (n * B * d₀) + lam_n / L) =
          lam_n * (n * v_l / L + v_l / (B * d₀)) := by
        field_simp [hn.ne', hB.ne', hd₀.ne', hL.ne']
        ring
      have hle := mul_le_mul_of_nonneg_left hcomb1 (by positivity : 0 ≤ n * v_l)
      linarith
    have hN_le_n : N * v_l / L ≤ n * v_l / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNn hvl.le) hL.le
    have hnpq : n * v_l ≤ n * p_q := mul_le_mul_of_nonneg_left hpq hn.le
    have htot : lam_n * (1 + N * v_l / L + v_l / (B * d₀)) ≤ n * p_q + lam_n := by
      have hstep : lam_n * (N * v_l / L + v_l / (B * d₀)) ≤
          lam_n * (n * v_l / L + v_l / (B * d₀)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam_nn
      linarith
    have hlhs_den : 0 < n * p_q + lam_n := by
      have hpq_pos : 0 < p_q := hvl.trans_le hpq
      positivity
    rw [div_le_iff₀ hlhs_den]
    calc
      lam_n = (1 + N * v_l / L + v_l / (B * d₀))⁻¹ *
          (lam_n * (1 + N * v_l / L + v_l / (B * d₀))) := by
        field_simp [hrhs_den.ne']
      _ ≤ (1 + N * v_l / L + v_l / (B * d₀))⁻¹ * (n * p_q + lam_n) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hrhs_den.le)

end BerryEsseen

