module

public import BerryEsseen.Probability.SignPartition
public import BerryEsseen.Probability.Reflection
public import BerryEsseen.Analysis.RadialPricingAndKBounds
public import BerryEsseen.Certificates.GapAndCentralCerts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signwise Hankel bounds, cubic losses, opposite-sign variance, and central-gap barriers

This file formalizes Lemma `j:core:moments` (`sections/core.tex`, lines 130–173),
the moment/defect algebra of Theorem `j:core:defect` (`sections/core.tex`,
lines 190–239), and clauses (a)–(b) of `j:local:moments` (`sections/acquisition.tex`,
lines 324–389) on actual Borel probability measures `P : ProbabilityMeasure ℝ`
satisfying `StandardizedLaw P`, retaining full generality with respect to atoms at `0`
wherever valid and isolating exact zero-atom hypotheses where required:

1. **Signwise moments and Cauchy/circle inequalities (`Lemma j:core:moments`,
   `Theorem j:core:defect`, `j:local:moments`(a)):**
   - `halfAbsMean P = E X_+ = E X_- = (1/2) E|X| > 0`, `a_± = (1 ± β)/2 > 0`,
     `b_± = (ρ ± γ)/2 > 0`, `m^2 ≤ a_+ a_- = (1 - β^2)/4`, `m ≤ 1/2`, `|β| < 1`,
     `a_±^2 ≤ m b_±`, `γ^2 + 4 m^2 ≤ ρ^2`.
   - `ρ ≥ (1 + β^2) / √(1 - β^2)` and `ρ ≥ (γ^2 + 2) / √(γ^2 + 4)`.
   - `γ` feasibility bounds `(1 + β)^{3/2} / √(1 - β) - ρ ≤ γ ≤ ρ - (1 - β)^{3/2} / √(1 + β)`
     and `m ≥ max{(1 + β^2)/(2ρ), a_+^2 / b_+, a_-^2 / b_-}`.
   - Gram projection `μ_4 ≥ ρ^2 + (γ - ρ β)^2 / (1 - β^2)` under finite fourth moment.

2. **Support-dependent `2 × 2` Hankel moment bounds and `C45` (`j:local:moments`(a)):**
   - Division-free `2 × 2` Hankel determinants, zero-diagonal off-diagonal-vanishing
     implications, and positive-denominator bounds for `p_s`, `c_{4,s}`, `c_{5,s}`
     on `{X > 0}` (under `x ≤ r_+` a.e. on `{x > 0}`, deriving local 4th/5th moment
     integrability automatically) and `{X < 0}` (under `-x ≤ r_-` a.e. on `{x < 0}`).
   - Certified linear `m` upper bound (`C45`): `2 m ≤ (R - ρ + 2 a + R a^2) / (a (2 R + a))`
     under `|X| ≤ R` a.e. and `0 < a` (proving `1 ≤ R` automatically).

3. **Three alternative cubic losses (`j:local:ext:weighted-cubic-loss`):**
   - `(ρ / 2) μ_4 - (1 / 4) η_5 ≤ ρ^3 / 4 - max L_1 (max L_2 L_3)` under finite fifth moment.

4. **Opposite-sign conditional variance (`j:local:moments`(b)):**
   - Exact product-measure conditional expectation on strict `{X X' < 0}` for every
     `StandardizedLaw P` (including `P({0}) > 0`), its specialization to
     `(1 + 4 m^2 + β)/(2 p) + (1 + 4 m^2 - β)/(2 (1 - p))` when `P({0}) = 0`, and its
     unconditional identity on the canonical sign-partition opposite-class event,
     together with convexity in `p ∈ (0, 1)` and affinity in `β`.

5. **Central-gap defect decomposition and quadratic barriers (`j:core:gap-defect`,
   `j:local:moments`(b)):**
   - Under `∀ᵐ x ∂P, x ≤ -A ∨ B ≤ x` (`0 < A`, `0 < B`), `R_± ≥ 0`, `T_± ≥ 0`,
     `T_± - 2 A_± R_± ≥ 0`, `A ≤ a_- / m`, `B ≤ a_+ / m`, `A B ≤ 1`, exact defect identity
     `D = m (√(σ + 1) A - √(σ - 1) B)^2 + (σ - 1) T_+ + (σ + 1) T_- + 3 (T_+ + T_- - J_o)`,
     `(A + B)^2 ≥ (ρ - D / (σ - 1)) / m`, and quadratic barriers for `B` and `A` with
     explicit positive-root lower bounds when `D < (σ - 1) b_+` or `D < (σ + 1) b_-`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-! ## Linear-combination integral helpers -/

private theorem integral_lin2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (c₁ c₂ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) := by
  rw [integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul]

private theorem integral_lin3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (c₁ c₂ c₃ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
  have h12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add h12 (h₃.const_mul c₃),
    integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem integral_lin4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (c₁ c₂ c₃ c₄ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) +
        c₃ * (∫ x, f₃ x ∂μ) + c₄ * (∫ x, f₄ x ∂μ) := by
  have h123 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) μ :=
    ((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)
  rw [integral_add h123 (h₄.const_mul c₄), integral_lin3 h₁ h₂ h₃, integral_const_mul]

private theorem integral_lin5 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ)
    (c₁ c₂ c₃ c₄ c₅ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) +
        c₄ * (∫ x, f₄ x ∂μ) + c₅ * (∫ x, f₅ x ∂μ) := by
  have h1234 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) μ :=
    (((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)).add (h₄.const_mul c₄)
  rw [integral_add h1234 (h₅.const_mul c₅), integral_lin4 h₁ h₂ h₃ h₄, integral_const_mul]

/-! ## Unnormalized signwise moments (retaining zero-atom generality) -/

/-- Half-absolute mean `m = E[X_+] = ∫_{x > 0} x dP` (`sections/core.tex`, line 139). -/
def halfAbsMean (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ)

/-- Positive-side unnormalized second moment `a_+ = E[X_+^2]` (`sections/core.tex`, line 138). -/
def posSecondMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ 2 ∂(P : Measure ℝ)

/-- Negative-side unnormalized second moment `a_- = E[X_-^2]` (`sections/core.tex`, line 138). -/
def negSecondMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Iio (0 : ℝ), x ^ 2 ∂(P : Measure ℝ)

/-- Positive-side unnormalized third moment `b_+ = E[X_+^3]` (`sections/core.tex`, line 138). -/
def posThirdMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), |x| ^ 3 ∂(P : Measure ℝ)

/-- Negative-side unnormalized third moment `b_- = E[X_-^3]` (`sections/core.tex`, line 138). -/
def negThirdMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Iio (0 : ℝ), |x| ^ 3 ∂(P : Measure ℝ)

/-- Positive-side unnormalized fourth moment `c_{4,+} = E[X_+^4]`. -/
def posFourthMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ 4 ∂(P : Measure ℝ)

/-- Negative-side unnormalized fourth moment `c_{4,-} = E[X_-^4]`. -/
def negFourthMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Iio (0 : ℝ), x ^ 4 ∂(P : Measure ℝ)

/-- Positive-side unnormalized fifth moment `c_{5,+} = E[X_+^5]`. -/
def posFifthMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), |x| ^ 5 ∂(P : Measure ℝ)

/-- Negative-side unnormalized fifth moment `c_{5,-} = E[X_-^5]`. -/
def negFifthMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Iio (0 : ℝ), |x| ^ 5 ∂(P : Measure ℝ)

/-- Helper: if `f 0 = 0`, integrating `f` on `(Set.Ioi 0)ᶜ` agrees with `Set.Iio 0`
regardless of whether `P` carries an atom at `0`. -/
theorem setIntegral_compl_Ioi_eq_Iio_of_zero {μ : Measure ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (∫ x in (Set.Ioi (0 : ℝ))ᶜ, f x ∂μ) = ∫ x in Set.Iio (0 : ℝ), f x ∂μ := by
  rw [← integral_indicator measurableSet_Ioi.compl, ← integral_indicator measurableSet_Iio]
  congr 1
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxc : x ∈ (Set.Ioi (0 : ℝ))ᶜ := not_lt.mpr hx.le
    have hxi : x ∈ Set.Iio (0 : ℝ) := hx
    rw [Set.indicator_of_mem hxc, Set.indicator_of_mem hxi]
  · have hxc : (0 : ℝ) ∈ (Set.Ioi (0 : ℝ))ᶜ := not_lt.mpr le_rfl
    have hxni : (0 : ℝ) ∉ Set.Iio (0 : ℝ) := not_lt.mpr le_rfl
    rw [Set.indicator_of_mem hxc, Set.indicator_of_notMem hxni, hf0]
  · have hxnc : x ∉ (Set.Ioi (0 : ℝ))ᶜ := fun h => h hx
    have hxni : x ∉ Set.Iio (0 : ℝ) := not_lt.mpr hx.le
    rw [Set.indicator_of_notMem hxnc, Set.indicator_of_notMem hxni]

theorem StandardizedLaw.integrable_abs {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : Integrable (fun x : ℝ => |x|) (P : Measure ℝ) := by
  simpa only [Real.norm_eq_abs] using hP.integrable_id.norm

/-- `halfAbsMean P > 0` for every standardized law. -/
theorem StandardizedLaw.halfAbsMean_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 0 < halfAbsMean P :=
  hP.integral_Ioi_zero_pos

/-- `halfAbsMean P = ∫ max x 0 dP`. -/
theorem halfAbsMean_eq_integral_max (P : ProbabilityMeasure ℝ) :
    halfAbsMean P = ∫ x : ℝ, max x 0 ∂(P : Measure ℝ) := by
  unfold halfAbsMean
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : 0 < x
  · have hxi : x ∈ Set.Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_mem hxi, max_eq_left hx.le]
  · have hxni : x ∉ Set.Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hxni, max_eq_right (not_lt.mp hx)]

/-- `E[X_-] = ∫_{x < 0} (-x) dP = halfAbsMean P`, unaffected by any atom at `0`. -/
theorem StandardizedLaw.integral_neg_Iio_eq_halfAbsMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x in Set.Iio (0 : ℝ), (-x) ∂(P : Measure ℝ)) = halfAbsMean P := by
  rw [← setIntegral_compl_Ioi_eq_Iio_of_zero neg_zero, integral_neg]
  have hsum := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_id
  rw [hP.mean_zero] at hsum
  change halfAbsMean P + ∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ) = 0 at hsum
  linarith

/-- `E|X| = 2 * halfAbsMean P` for every standardized law. -/
theorem StandardizedLaw.integral_abs_eq_two_mul_halfAbsMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, |x| ∂(P : Measure ℝ)) = 2 * halfAbsMean P := by
  rw [← integral_add_compl measurableSet_Ioi hP.integrable_abs]
  have hp : (∫ x in Set.Ioi (0 : ℝ), |x| ∂(P : Measure ℝ)) = halfAbsMean P :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx => abs_of_pos hx
  have hn : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, |x| ∂(P : Measure ℝ)) = halfAbsMean P := by
    rw [setIntegral_compl_Ioi_eq_Iio_of_zero abs_zero]
    have hc : EqOn (fun x : ℝ => |x|) (fun x : ℝ => -x) (Set.Iio 0) :=
      fun _ hx => abs_of_neg hx
    rw [setIntegral_congr_fun measurableSet_Iio hc, hP.integral_neg_Iio_eq_halfAbsMean]
  rw [hp, hn]
  ring

theorem posSecondMoment_add_negSecondMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    posSecondMoment P + negSecondMoment P = 1 := by
  have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_sq
  rw [hP.second_moment_one, setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)] at h
  exact h

theorem posSecondMoment_sub_negSecondMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    posSecondMoment P - negSecondMoment P = signedSecondMoment P := by
  have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_mul_abs
  have hp : (∫ x in Set.Ioi (0 : ℝ), x * |x| ∂(P : Measure ℝ)) = posSecondMoment P := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]; ring
  have hn : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x * |x| ∂(P : Measure ℝ)) = -negSecondMoment P := by
    rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)]
    have hc : EqOn (fun x : ℝ => x * |x|) (fun x : ℝ => -(x ^ 2)) (Set.Iio 0) := by
      intro x hx
      change x * |x| = -(x ^ 2)
      rw [abs_of_neg hx]; ring
    rw [setIntegral_congr_fun measurableSet_Iio hc, integral_neg]
    rfl
  rw [hp, hn] at h
  change posSecondMoment P + -negSecondMoment P = signedSecondMoment P at h
  linarith

theorem posSecondMoment_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    posSecondMoment P = (1 + signedSecondMoment P) / 2 := by
  linarith [posSecondMoment_add_negSecondMoment hP, posSecondMoment_sub_negSecondMoment hP]

theorem negSecondMoment_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    negSecondMoment P = (1 - signedSecondMoment P) / 2 := by
  linarith [posSecondMoment_add_negSecondMoment hP, posSecondMoment_sub_negSecondMoment hP]

theorem posThirdMoment_add_negThirdMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    posThirdMoment P + negThirdMoment P = thirdAbsoluteMoment P := by
  have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_abs_cube
  rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)] at h
  exact h

theorem posThirdMoment_sub_negThirdMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    posThirdMoment P - negThirdMoment P = thirdSignedMoment P := by
  have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_cube
  have hp : (∫ x in Set.Ioi (0 : ℝ), x ^ 3 ∂(P : Measure ℝ)) = posThirdMoment P := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]
  have hn : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ^ 3 ∂(P : Measure ℝ)) = -negThirdMoment P := by
    rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)]
    have hc : EqOn (fun x : ℝ => x ^ 3) (fun x : ℝ => -(|x| ^ 3)) (Set.Iio 0) := by
      intro x hx
      change x ^ 3 = -(|x| ^ 3)
      rw [abs_of_neg hx]; ring
    rw [setIntegral_congr_fun measurableSet_Iio hc, integral_neg]
    rfl
  rw [hp, hn] at h
  change posThirdMoment P + -negThirdMoment P = thirdSignedMoment P at h
  linarith

theorem posThirdMoment_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
  linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]

theorem negThirdMoment_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
  linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]

theorem posFourthMoment_add_negFourthMoment {P : ProbabilityMeasure ℝ}
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    posFourthMoment P + negFourthMoment P = fourthMoment P := by
  have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi h4
  rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)] at h
  exact h

theorem posFifthMoment_add_negFifthMoment {P : ProbabilityMeasure ℝ}
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    posFifthMoment P + negFifthMoment P = fifthAbsoluteMoment P := by
  have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi h5
  rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)] at h
  exact h

/-! ## Behavior of moments under `reflectedLaw` -/

theorem signedSecondMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    signedSecondMoment (reflectedLaw P) = -signedSecondMoment P := by
  unfold signedSecondMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg, neg_mul, integral_neg]

private theorem thirdSignedMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    thirdSignedMoment (reflectedLaw P) = -thirdSignedMoment P := by
  unfold thirdSignedMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  have h : (fun x : ℝ => (-x) ^ 3) = fun x : ℝ => -(x ^ 3) := by funext x; ring
  rw [h, integral_neg]

private theorem fourthMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    fourthMoment (reflectedLaw P) = fourthMoment P := by
  unfold fourthMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  have h : (fun x : ℝ => (-x) ^ 4) = fun x : ℝ => x ^ 4 := by funext x; ring
  rw [h]

private theorem fifthAbsoluteMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    fifthAbsoluteMoment (reflectedLaw P) = fifthAbsoluteMoment P := by
  unfold fifthAbsoluteMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

theorem measureReal_Ioi_reflectedLaw (P : ProbabilityMeasure ℝ) :
    (reflectedLaw P : Measure ℝ).real (Set.Ioi 0) = (P : Measure ℝ).real (Set.Iio 0) := by
  rw [reflectedLaw_coe, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, neg_pos]

/-- Helper: set integral on `Set.Ioi 0` under `reflectedLaw P` transfers to `Set.Iio 0` under `P`. -/
private theorem setIntegral_Ioi_reflectedLaw (P : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (reflectedLaw P : Measure ℝ)) :
    (∫ x in Set.Ioi (0 : ℝ), f x ∂(reflectedLaw P : Measure ℝ)) =
      ∫ x in Set.Iio (0 : ℝ), f (-x) ∂(P : Measure ℝ) := by
  rw [← integral_indicator measurableSet_Ioi, reflectedLaw_coe,
    integral_map (by fun_prop) (hf.indicator measurableSet_Ioi),
    ← integral_indicator measurableSet_Iio]
  congr 1
  funext x
  change (Set.Ioi (0 : ℝ)).indicator f (-x) = (Set.Iio (0 : ℝ)).indicator (fun y => f (-y)) x
  by_cases hx : x < 0
  · have hnx : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hx
    have hxi : x ∈ Set.Iio (0 : ℝ) := hx
    rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hxi]
  · have hnx : -x ∉ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi, not_lt]
      linarith [not_lt.mp hx]
    have hxni : x ∉ Set.Iio (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hxni]

theorem StandardizedLaw.halfAbsMean_reflectedLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    halfAbsMean (reflectedLaw P) = halfAbsMean P := by
  unfold halfAbsMean
  rw [setIntegral_Ioi_reflectedLaw P (by fun_prop)]
  exact hP.integral_neg_Iio_eq_halfAbsMean

theorem posSecondMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    posSecondMoment (reflectedLaw P) = negSecondMoment P := by
  unfold posSecondMoment negSecondMoment
  rw [setIntegral_Ioi_reflectedLaw P (by fun_prop)]
  simp only [neg_sq]

theorem posThirdMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    posThirdMoment (reflectedLaw P) = negThirdMoment P := by
  unfold posThirdMoment negThirdMoment
  rw [setIntegral_Ioi_reflectedLaw P (by fun_prop)]
  simp only [abs_neg]

theorem posFourthMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    posFourthMoment (reflectedLaw P) = negFourthMoment P := by
  unfold posFourthMoment negFourthMoment
  rw [setIntegral_Ioi_reflectedLaw P (by fun_prop)]
  have h : (fun x : ℝ => (-x) ^ 4) = fun x : ℝ => x ^ 4 := by funext x; ring
  simp only [h]

theorem posFifthMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    posFifthMoment (reflectedLaw P) = negFifthMoment P := by
  unfold posFifthMoment negFifthMoment
  rw [setIntegral_Ioi_reflectedLaw P (by fun_prop)]
  simp only [abs_neg]

/-! ## Signwise Cauchy–Schwarz, Lemma `j:core:moments`, and feasibility (`j:local:moments`(a)) -/

/-- `m^2 ≤ P(X > 0) * a_+`. -/
theorem StandardizedLaw.halfAbsMean_sq_le_pos_prob_mul_second {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    halfAbsMean P ^ 2 ≤ (P : Measure ℝ).real (Set.Ioi 0) * posSecondMoment P := by
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  set m := halfAbsMean P
  have hp_pos : 0 < p := hP.real_positive_weight_mem_Ioo.1
  have hp_rest : ((P : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).real Set.univ = p := by
    dsimp [p]
    rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
  have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), (p * x - m) ^ 2 ∂(P : Measure ℝ) :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun x : ℝ => (p * x - m) ^ 2) =
      fun x : ℝ => p ^ 2 * x ^ 2 + (-2 * p * m) * x + m ^ 2 * (1 : ℝ) := by
    funext x; ring
  rw [hexp, integral_lin3 hP.integrable_sq.restrict hP.integrable_id.restrict (integrable_const 1),
    integral_const, hp_rest, smul_eq_mul, mul_one] at hnn
  change 0 ≤ p ^ 2 * posSecondMoment P + (-2 * p * m) * m + m ^ 2 * p at hnn
  have hfac : p ^ 2 * posSecondMoment P + (-2 * p * m) * m + m ^ 2 * p =
      p * (p * posSecondMoment P - m ^ 2) := by ring
  rw [hfac] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn hp_pos]

/-- `m^2 ≤ P(X < 0) * a_-`. -/
theorem StandardizedLaw.halfAbsMean_sq_le_neg_prob_mul_second {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    halfAbsMean P ^ 2 ≤ (P : Measure ℝ).real (Set.Iio 0) * negSecondMoment P := by
  have h := hP.reflected.halfAbsMean_sq_le_pos_prob_mul_second
  rwa [hP.halfAbsMean_reflectedLaw, measureReal_Ioi_reflectedLaw,
    posSecondMoment_reflectedLaw] at h

/-- Strict positivity `0 < a_+` and `0 < a_-`. -/
theorem StandardizedLaw.pos_and_neg_secondMoment_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 < posSecondMoment P ∧ 0 < negSecondMoment P := by
  have hm2 : 0 < halfAbsMean P ^ 2 := sq_pos_of_pos hP.halfAbsMean_pos
  have hp : 0 ≤ (P : Measure ℝ).real (Set.Ioi 0) := measureReal_nonneg
  have hq : 0 ≤ (P : Measure ℝ).real (Set.Iio 0) := measureReal_nonneg
  exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le hm2 hP.halfAbsMean_sq_le_pos_prob_mul_second) hp,
    pos_of_mul_pos_right (lt_of_lt_of_le hm2 hP.halfAbsMean_sq_le_neg_prob_mul_second) hq⟩

/-- **Part 2 of Lemma `j:core:moments` (`sections/core.tex`, line 134):**
`|β| = |E[X |X|]| < 1` for every standardized law. -/
theorem StandardizedLaw.abs_signedSecondMoment_lt_one {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    |signedSecondMoment P| < 1 := by
  obtain ⟨hpos, hneg⟩ := hP.pos_and_neg_secondMoment_pos
  rw [posSecondMoment_eq hP] at hpos
  rw [negSecondMoment_eq hP] at hneg
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Cauchy–Schwarz `m^2 ≤ a_+ * a_- = (1 - β^2) / 4` (`sections/core.tex`, line 145;
`sections/acquisition.tex`, line 327), allowing any atom at `0`. -/
theorem StandardizedLaw.halfAbsMean_sq_le_second_prod {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    halfAbsMean P ^ 2 ≤ posSecondMoment P * negSecondMoment P := by
  obtain ⟨ha_pos, ha_neg⟩ := hP.pos_and_neg_secondMoment_pos
  have h1 : halfAbsMean P ^ 2 / posSecondMoment P ≤ (P : Measure ℝ).real (Set.Ioi 0) :=
    (div_le_iff₀ ha_pos).mpr (by linarith [hP.halfAbsMean_sq_le_pos_prob_mul_second])
  have h2 : halfAbsMean P ^ 2 / negSecondMoment P ≤ (P : Measure ℝ).real (Set.Iio 0) :=
    (div_le_iff₀ ha_neg).mpr (by linarith [hP.halfAbsMean_sq_le_neg_prob_mul_second])
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => lt_asymm hx1 hx2
  have hprob : (P : Measure ℝ).real (Set.Ioi 0) + (P : Measure ℝ).real (Set.Iio 0) ≤ 1 := by
    rw [← measureReal_union hdisj measurableSet_Iio]
    exact measureReal_le_one
  have hsum : halfAbsMean P ^ 2 * (posSecondMoment P + negSecondMoment P) /
      (posSecondMoment P * negSecondMoment P) ≤ 1 := by
    have heq : halfAbsMean P ^ 2 * (posSecondMoment P + negSecondMoment P) /
        (posSecondMoment P * negSecondMoment P) =
        halfAbsMean P ^ 2 / posSecondMoment P + halfAbsMean P ^ 2 / negSecondMoment P := by
      field_simp [ha_pos.ne', ha_neg.ne']
      ring
    linarith
  rw [posSecondMoment_add_negSecondMoment hP, mul_one,
    div_le_one (mul_pos ha_pos ha_neg)] at hsum
  exact hsum

/-- `4 * m^2 ≤ 1 - β^2` and `m ≤ 1 / 2`. -/
theorem StandardizedLaw.four_mul_halfAbsMean_sq_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    4 * halfAbsMean P ^ 2 ≤ 1 - signedSecondMoment P ^ 2 ∧ halfAbsMean P ≤ 1 / 2 := by
  have h := hP.halfAbsMean_sq_le_second_prod
  rw [posSecondMoment_eq hP, negSecondMoment_eq hP] at h
  have h4 : 4 * halfAbsMean P ^ 2 ≤ 1 - signedSecondMoment P ^ 2 := by linarith
  have hm : halfAbsMean P ≤ 1 / 2 := by
    nlinarith [sq_nonneg (signedSecondMoment P), hP.halfAbsMean_pos]
  exact ⟨h4, hm⟩

/-- Signwise Cauchy–Schwarz `a_+^2 ≤ m * b_+` (`sections/core.tex`, line 143). -/
theorem StandardizedLaw.posSecondMoment_sq_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    posSecondMoment P ^ 2 ≤ halfAbsMean P * posThirdMoment P := by
  set m := halfAbsMean P
  set a := posSecondMoment P
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), |x| * (m * |x| - a) ^ 2 ∂(P : Measure ℝ) :=
    integral_nonneg fun x => mul_nonneg (abs_nonneg x) (sq_nonneg _)
  have hexp : (fun x : ℝ => |x| * (m * |x| - a) ^ 2) =
      fun x : ℝ => m ^ 2 * |x| ^ 3 + (-2 * m * a) * x ^ 2 + a ^ 2 * |x| := by
    funext x
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    calc |x| * (m * |x| - a) ^ 2
        = m ^ 2 * |x| ^ 3 + (-2 * m * a) * |x| ^ 2 + a ^ 2 * |x| := by ring
      _ = m ^ 2 * |x| ^ 3 + (-2 * m * a) * x ^ 2 + a ^ 2 * |x| := by rw [hsq]
  have hm_abs : (∫ x in Set.Ioi (0 : ℝ), |x| ∂(P : Measure ℝ)) = m :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx => abs_of_pos hx
  rw [hexp, integral_lin3 hP.integrable_abs_cube.restrict hP.integrable_sq.restrict
    hP.integrable_abs.restrict, hm_abs] at hnn
  change 0 ≤ m ^ 2 * posThirdMoment P + (-2 * m * a) * a + a ^ 2 * m at hnn
  have hfac : m ^ 2 * posThirdMoment P + (-2 * m * a) * a + a ^ 2 * m =
      m * (m * posThirdMoment P - a ^ 2) := by ring
  rw [hfac] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn hm_pos]

/-- Signwise Cauchy–Schwarz `a_-^2 ≤ m * b_-` (`sections/core.tex`, line 143). -/
theorem StandardizedLaw.negSecondMoment_sq_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    negSecondMoment P ^ 2 ≤ halfAbsMean P * negThirdMoment P := by
  have h := hP.reflected.posSecondMoment_sq_le
  rwa [posSecondMoment_reflectedLaw, hP.halfAbsMean_reflectedLaw,
    posThirdMoment_reflectedLaw] at h

/-- Strict positivity `0 < b_+` and `0 < b_-`. -/
theorem StandardizedLaw.pos_and_neg_thirdMoment_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 < posThirdMoment P ∧ 0 < negThirdMoment P := by
  obtain ⟨ha_pos, ha_neg⟩ := hP.pos_and_neg_secondMoment_pos
  have hm_nn : 0 ≤ halfAbsMean P := hP.halfAbsMean_pos.le
  exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos ha_pos) hP.posSecondMoment_sq_le) hm_nn,
    pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos ha_neg) hP.negSecondMoment_sq_le) hm_nn⟩

/-- **Circle inequality (`Theorem j:core:defect`, `sections/core.tex`, line 192):**
`γ^2 + 4 * m^2 ≤ ρ^2` for every standardized law. -/
theorem StandardizedLaw.circle_inequality {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    thirdSignedMoment P ^ 2 + 4 * halfAbsMean P ^ 2 ≤ thirdAbsoluteMoment P ^ 2 := by
  have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hm2_pos : 0 < halfAbsMean P ^ 2 := sq_pos_of_pos hm_pos
  have ha1 := hP.posSecondMoment_sq_le
  have ha2 := hP.negSecondMoment_sq_le
  have hm_prod := hP.halfAbsMean_sq_le_second_prod
  have hprod : (posSecondMoment P * negSecondMoment P) ^ 2 ≤
      halfAbsMean P ^ 2 * (posThirdMoment P * negThirdMoment P) := by
    have hmul : posSecondMoment P ^ 2 * negSecondMoment P ^ 2 ≤
        (halfAbsMean P * posThirdMoment P) * (halfAbsMean P * negThirdMoment P) :=
      mul_le_mul ha1 ha2 (sq_nonneg _) (mul_nonneg hm_pos.le hP.pos_and_neg_thirdMoment_pos.1.le)
    linarith
  have hm4 : halfAbsMean P ^ 4 ≤ (posSecondMoment P * negSecondMoment P) ^ 2 := by
    nlinarith [hm_prod, sq_nonneg (halfAbsMean P)]
  have hb_prod : halfAbsMean P ^ 2 ≤ posThirdMoment P * negThirdMoment P := by
    have hle : halfAbsMean P ^ 2 * halfAbsMean P ^ 2 ≤
        halfAbsMean P ^ 2 * (posThirdMoment P * negThirdMoment P) := by linarith
    exact le_of_mul_le_mul_left hle hm2_pos
  rw [← posThirdMoment_sub_negThirdMoment hP, ← posThirdMoment_add_negThirdMoment hP]
  nlinarith

/-- **Part 3 of Lemma `j:core:moments` (`sections/core.tex`, line 134):**
`(1 + β^2) / √(1 - β^2) ≤ ρ` for every standardized law. -/
theorem StandardizedLaw.rho_ge_of_beta {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (1 + signedSecondMoment P ^ 2) / Real.sqrt (1 - signedSecondMoment P ^ 2) ≤
      thirdAbsoluteMoment P := by
  set β := signedSecondMoment P
  set m := halfAbsMean P
  have hβ_lt : |β| < 1 := hP.abs_signedSecondMoment_lt_one
  have h1mβ2 : 0 < 1 - β ^ 2 := by nlinarith [sq_abs β, abs_nonneg β]
  have hsqrt_pos : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr h1mβ2
  have hm_le : 2 * m ≤ Real.sqrt (1 - β ^ 2) := by
    have h4 := hP.four_mul_halfAbsMean_sq_le.1
    have h2m_nn : 0 ≤ 2 * m := mul_nonneg (by norm_num) hP.halfAbsMean_pos.le
    rw [← Real.sqrt_sq h2m_nn]
    exact Real.sqrt_le_sqrt (by linarith)
  have hm_rho : 1 + β ^ 2 ≤ 2 * m * thirdAbsoluteMoment P := by
    have hsum := posThirdMoment_add_negThirdMoment hP
    have h1 := hP.posSecondMoment_sq_le
    have h2 := hP.negSecondMoment_sq_le
    rw [posSecondMoment_eq hP] at h1
    rw [negSecondMoment_eq hP] at h2
    nlinarith
  rw [div_le_iff₀ hsqrt_pos]
  have hmul := mul_le_mul_of_nonneg_right hm_le (thirdAbsoluteMoment_nonneg P)
  linarith

/-- **Part 1 of Lemma `j:core:moments` (`sections/core.tex`, line 133):**
`(γ^2 + 2) / √(γ^2 + 4) ≤ ρ` for every standardized law. -/
theorem StandardizedLaw.rho_ge_of_gamma {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (thirdSignedMoment P ^ 2 + 2) / Real.sqrt (thirdSignedMoment P ^ 2 + 4) ≤
      thirdAbsoluteMoment P := by
  set a_p := posSecondMoment P
  set a_n := negSecondMoment P
  set b_p := posThirdMoment P
  set b_n := negThirdMoment P
  set γ := thirdSignedMoment P
  set ρ := thirdAbsoluteMoment P
  obtain ⟨hap, han⟩ := hP.pos_and_neg_secondMoment_pos
  have hm_le_sqrt : halfAbsMean P ≤ Real.sqrt (a_p * a_n) :=
    Real.le_sqrt_of_sq_le hP.halfAbsMean_sq_le_second_prod
  set t := Real.sqrt (a_p / a_n)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hap han)
  have ht2 : t ^ 2 = a_p / a_n := Real.sq_sqrt (div_nonneg hap.le han.le)
  have htp : a_p = a_n * t ^ 2 := by
    rw [ht2, mul_div_cancel₀ a_p han.ne']
  have han_eq : a_n = 1 / (1 + t ^ 2) := by
    have hsum : a_p + a_n = 1 := posSecondMoment_add_negSecondMoment hP
    have h1 : a_n * (1 + t ^ 2) = 1 := by linarith [htp, hsum]
    exact eq_div_of_mul_eq (by positivity) h1
  have hap_eq : a_p = t ^ 2 / (1 + t ^ 2) := by
    rw [htp, han_eq]; ring
  have hsqrt_prod : Real.sqrt (a_p * a_n) = t / (1 + t ^ 2) := by
    have hprod : a_p * a_n = (t / (1 + t ^ 2)) ^ 2 := by
      rw [hap_eq, han_eq]; ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hbp_ge : t ^ 3 / (1 + t ^ 2) ≤ b_p := by
    have h1 : a_p ^ 2 ≤ Real.sqrt (a_p * a_n) * b_p :=
      hP.posSecondMoment_sq_le.trans
        (mul_le_mul_of_nonneg_right hm_le_sqrt hP.pos_and_neg_thirdMoment_pos.1.le)
    rw [hsqrt_prod, hap_eq] at h1
    have hden : 0 < t / (1 + t ^ 2) := by positivity
    have h2 : (t ^ 2 / (1 + t ^ 2)) ^ 2 / (t / (1 + t ^ 2)) ≤ b_p :=
      (div_le_iff₀ hden).mpr (by linarith)
    have hsimp : (t ^ 2 / (1 + t ^ 2)) ^ 2 / (t / (1 + t ^ 2)) = t ^ 3 / (1 + t ^ 2) := by
      field_simp [ht_pos.ne', (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne']
    rwa [hsimp] at h2
  have hbn_ge : 1 / (t * (1 + t ^ 2)) ≤ b_n := by
    have h1 : a_n ^ 2 ≤ Real.sqrt (a_p * a_n) * b_n :=
      hP.negSecondMoment_sq_le.trans
        (mul_le_mul_of_nonneg_right hm_le_sqrt hP.pos_and_neg_thirdMoment_pos.2.le)
    rw [hsqrt_prod, han_eq] at h1
    have hden : 0 < t / (1 + t ^ 2) := by positivity
    have h2 : (1 / (1 + t ^ 2)) ^ 2 / (t / (1 + t ^ 2)) ≤ b_n :=
      (div_le_iff₀ hden).mpr (by linarith)
    have hsimp : (1 / (1 + t ^ 2)) ^ 2 / (t / (1 + t ^ 2)) = 1 / (t * (1 + t ^ 2)) := by
      field_simp [ht_pos.ne', (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne']
    rwa [hsimp] at h2
  set s := Real.sqrt (γ ^ 2 + 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = γ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  set t₀ := (γ + s) / 2
  have ht₀_pos : 0 < t₀ := by
    have habs : |γ| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg γ) (by linarith)
    have hneg : -s < γ := (abs_lt.mp habs).1
    dsimp [t₀]
    linarith
  have ht₀_quad : t₀ ^ 2 - γ * t₀ - 1 = 0 := by
    dsimp [t₀]
    nlinarith [hs2]
  have hf_diff : t₀ ^ 3 / (1 + t₀ ^ 2) - 1 / (t₀ * (1 + t₀ ^ 2)) = γ := by
    have h1 : 0 < 1 + t₀ ^ 2 := by positivity
    field_simp [ht₀_pos.ne', h1.ne']
    nlinarith [ht₀_quad]
  have hf_sum : t₀ ^ 3 / (1 + t₀ ^ 2) + 1 / (t₀ * (1 + t₀ ^ 2)) = (γ ^ 2 + 2) / s := by
    have h1 : 0 < 1 + t₀ ^ 2 := by positivity
    have hsum_t : t₀ ^ 2 + 1 = s * t₀ := by
      dsimp [t₀]
      nlinarith [hs2]
    have ht4 : t₀ ^ 4 + 1 = t₀ ^ 2 * (γ ^ 2 + 2) := by
      calc t₀ ^ 4 + 1 = (t₀ ^ 2 - 1) ^ 2 + 2 * t₀ ^ 2 := by ring
        _ = (γ * t₀) ^ 2 + 2 * t₀ ^ 2 := by
            have hq : t₀ ^ 2 - 1 = γ * t₀ := by linarith [ht₀_quad]
            rw [hq]
        _ = t₀ ^ 2 * (γ ^ 2 + 2) := by ring
    field_simp [ht₀_pos.ne', h1.ne', hs_pos.ne']
    calc (t₀ ^ 4 + 1) * s = t₀ ^ 2 * (γ ^ 2 + 2) * s := by rw [ht4]
      _ = t₀ * (s * t₀) * (γ ^ 2 + 2) := by ring
      _ = t₀ * (1 + t₀ ^ 2) * (γ ^ 2 + 2) := by rw [← hsum_t]; ring
  by_cases hcmp : t₀ ≤ t
  · have hmono : t₀ ^ 3 / (1 + t₀ ^ 2) ≤ t ^ 3 / (1 + t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hid : t ^ 3 * (1 + t₀ ^ 2) - t₀ ^ 3 * (1 + t ^ 2) =
          (t - t₀) * (t ^ 2 + t * t₀ + t₀ ^ 2 + t ^ 2 * t₀ ^ 2) := by ring
      have hnn : 0 ≤ (t - t₀) * (t ^ 2 + t * t₀ + t₀ ^ 2 + t ^ 2 * t₀ ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hcmp) (by positivity)
      linarith
    have hrho_eq : ρ = 2 * b_p - γ := by
      linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
    linarith [hbp_ge, hmono, hf_diff, hf_sum, hrho_eq]
  · have hcmp' : t ≤ t₀ := (not_le.mp hcmp).le
    have hmono : 1 / (t₀ * (1 + t₀ ^ 2)) ≤ 1 / (t * (1 + t ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hid : 1 * (t₀ * (1 + t₀ ^ 2)) - 1 * (t * (1 + t ^ 2)) =
          (t₀ - t) * (1 + t₀ ^ 2 + t₀ * t + t ^ 2) := by ring
      have hnn : 0 ≤ (t₀ - t) * (1 + t₀ ^ 2 + t₀ * t + t ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hcmp') (by positivity)
      linarith
    have hrho_eq : ρ = 2 * b_n + γ := by
      linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
    linarith [hbn_ge, hmono, hf_diff, hf_sum, hrho_eq]

/-- **`γ` feasibility bounds (`j:local:moments`(a), `sections/acquisition.tex`, lines 330–331):**
`(1 + β) √(1 + β) / √(1 - β) - ρ ≤ γ ≤ ρ - (1 - β) √(1 - β) / √(1 + β)`. -/
theorem StandardizedLaw.gamma_feasibility_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (1 + signedSecondMoment P) * Real.sqrt (1 + signedSecondMoment P) /
        Real.sqrt (1 - signedSecondMoment P) - thirdAbsoluteMoment P ≤ thirdSignedMoment P ∧
      thirdSignedMoment P ≤ thirdAbsoluteMoment P -
        (1 - signedSecondMoment P) * Real.sqrt (1 - signedSecondMoment P) /
          Real.sqrt (1 + signedSecondMoment P) := by
  have haux : ∀ {Q : ProbabilityMeasure ℝ}, StandardizedLaw Q →
      (1 + signedSecondMoment Q) * Real.sqrt (1 + signedSecondMoment Q) /
        Real.sqrt (1 - signedSecondMoment Q) - thirdAbsoluteMoment Q ≤ thirdSignedMoment Q := by
    intro Q hQ
    obtain ⟨hap, han⟩ := hQ.pos_and_neg_secondMoment_pos
    have hm_le : halfAbsMean Q ≤ Real.sqrt (posSecondMoment Q * negSecondMoment Q) :=
      Real.le_sqrt_of_sq_le hQ.halfAbsMean_sq_le_second_prod
    have h1 : posSecondMoment Q ^ 2 ≤
        Real.sqrt (posSecondMoment Q * negSecondMoment Q) * posThirdMoment Q :=
      hQ.posSecondMoment_sq_le.trans
        (mul_le_mul_of_nonneg_right hm_le hQ.pos_and_neg_thirdMoment_pos.1.le)
    rw [Real.sqrt_mul hap.le] at h1
    have hsq_p : Real.sqrt (posSecondMoment Q) * Real.sqrt (posSecondMoment Q) =
        posSecondMoment Q := Real.mul_self_sqrt hap.le
    have h2 : posSecondMoment Q * Real.sqrt (posSecondMoment Q) ≤
        Real.sqrt (negSecondMoment Q) * posThirdMoment Q := by
      have hpos : 0 < Real.sqrt (posSecondMoment Q) := Real.sqrt_pos.mpr hap
      nlinarith
    have h3 : posSecondMoment Q * Real.sqrt (posSecondMoment Q) /
        Real.sqrt (negSecondMoment Q) ≤ posThirdMoment Q :=
      (div_le_iff₀ (Real.sqrt_pos.mpr han)).mpr (by linarith)
    rw [posSecondMoment_eq hQ, negSecondMoment_eq hQ, posThirdMoment_eq hQ] at h3
    have h1p : 0 ≤ 1 + signedSecondMoment Q := by linarith [posSecondMoment_eq hQ, hap]
    have h1m : 0 < 1 - signedSecondMoment Q := by linarith [negSecondMoment_eq hQ, han]
    have hrad : Real.sqrt ((1 + signedSecondMoment Q) / 2) /
        Real.sqrt ((1 - signedSecondMoment Q) / 2) =
        Real.sqrt (1 + signedSecondMoment Q) / Real.sqrt (1 - signedSecondMoment Q) := by
      rw [← Real.sqrt_div (div_nonneg h1p (by norm_num)), ← Real.sqrt_div h1p]
      congr 1
      field_simp [h1m.ne']
    have hrew : (1 + signedSecondMoment Q) / 2 * Real.sqrt ((1 + signedSecondMoment Q) / 2) /
        Real.sqrt ((1 - signedSecondMoment Q) / 2) =
        ((1 + signedSecondMoment Q) * Real.sqrt (1 + signedSecondMoment Q) /
          Real.sqrt (1 - signedSecondMoment Q)) / 2 := by
      calc (1 + signedSecondMoment Q) / 2 * Real.sqrt ((1 + signedSecondMoment Q) / 2) /
          Real.sqrt ((1 - signedSecondMoment Q) / 2)
          = ((1 + signedSecondMoment Q) / 2) *
              (Real.sqrt ((1 + signedSecondMoment Q) / 2) /
                Real.sqrt ((1 - signedSecondMoment Q) / 2)) := by ring
        _ = ((1 + signedSecondMoment Q) / 2) *
              (Real.sqrt (1 + signedSecondMoment Q) / Real.sqrt (1 - signedSecondMoment Q)) := by
              rw [hrad]
        _ = ((1 + signedSecondMoment Q) * Real.sqrt (1 + signedSecondMoment Q) /
              Real.sqrt (1 - signedSecondMoment Q)) / 2 := by ring
    rw [hrew] at h3
    linarith
  refine ⟨haux hP, ?_⟩
  have href := haux hP.reflected
  rw [signedSecondMoment_reflectedLaw, thirdAbsoluteMoment_reflectedLaw,
    thirdSignedMoment_reflectedLaw] at href
  have h1 : 1 + -signedSecondMoment P = 1 - signedSecondMoment P := by ring
  have h2 : 1 - -signedSecondMoment P = 1 + signedSecondMoment P := by ring
  rw [h1, h2] at href
  linarith

/-- **`m` lower bounds (`j:local:moments`(a), `sections/acquisition.tex`, line 332):**
`max ((1 + β^2) / (2 ρ)) (max (a_+^2 / b_+) (a_-^2 / b_-)) ≤ m`. -/
theorem StandardizedLaw.halfAbsMean_ge_max {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    max ((1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P))
      (max (posSecondMoment P ^ 2 / posThirdMoment P)
        (negSecondMoment P ^ 2 / negThirdMoment P)) ≤ halfAbsMean P := by
  obtain ⟨hbp, hbn⟩ := hP.pos_and_neg_thirdMoment_pos
  have h1 : posSecondMoment P ^ 2 / posThirdMoment P ≤ halfAbsMean P :=
    (div_le_iff₀ hbp).mpr (by linarith [hP.posSecondMoment_sq_le])
  have h2 : negSecondMoment P ^ 2 / negThirdMoment P ≤ halfAbsMean P :=
    (div_le_iff₀ hbn).mpr (by linarith [hP.negSecondMoment_sq_le])
  have h3 : (1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) ≤ halfAbsMean P := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hP.thirdAbsoluteMoment_pos)]
    have hs := posThirdMoment_add_negThirdMoment hP
    have hp := hP.posSecondMoment_sq_le
    have hn := hP.negSecondMoment_sq_le
    rw [posSecondMoment_eq hP] at hp
    rw [negSecondMoment_eq hP] at hn
    nlinarith
  exact max_le h3 (max_le h1 h2)

/-- **Gram projection (`j:local:moments`(a), `sections/acquisition.tex`, line 335):**
for every standardized law with finite fourth moment,
`ρ^2 + (γ - ρ * β)^2 / (1 - β^2) ≤ μ_4`. -/
theorem StandardizedLaw.fourthMoment_ge_gram_projection {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    thirdAbsoluteMoment P ^ 2 +
      (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 /
        (1 - signedSecondMoment P ^ 2) ≤ fourthMoment P := by
  set ρ := thirdAbsoluteMoment P
  set β := signedSecondMoment P
  set γ := thirdSignedMoment P
  set δ := γ - ρ * β
  have hβ_lt : |β| < 1 := hP.abs_signedSecondMoment_lt_one
  have h1mβ2 : 0 < 1 - β ^ 2 := by nlinarith [sq_abs β, abs_nonneg β]
  set c := δ / (1 - β ^ 2)
  have hnn : 0 ≤ ∫ x : ℝ, (x * |x| - ρ * x - c * (|x| - β * x)) ^ 2 ∂(P : Measure ℝ) :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun x : ℝ => (x * |x| - ρ * x - c * (|x| - β * x)) ^ 2) =
      fun x : ℝ => 1 * x ^ 4 + (ρ ^ 2 + c ^ 2 * (1 + β ^ 2) - 2 * ρ * c * β) * x ^ 2 +
        (-(2 * ρ - 2 * c * β)) * |x| ^ 3 + (-2 * c) * x ^ 3 +
        (2 * ρ * c - 2 * c ^ 2 * β) * (x * |x|) := by
    funext x
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    have h4eq : (x * |x|) ^ 2 = x ^ 4 := by
      calc (x * |x|) ^ 2 = x ^ 2 * |x| ^ 2 := by ring
        _ = x ^ 4 := by rw [hsq]; ring
    have h3eq : x ^ 2 * |x| = |x| ^ 3 := by rw [← hsq]; ring
    calc (x * |x| - ρ * x - c * (|x| - β * x)) ^ 2
        = (x * |x|) ^ 2 + ρ ^ 2 * x ^ 2 + c ^ 2 * (|x| ^ 2 - 2 * β * (x * |x|) + β ^ 2 * x ^ 2) -
            2 * ρ * (x ^ 2 * |x|) - 2 * c * (x * |x| ^ 2 - β * (x ^ 2 * |x|)) +
            2 * ρ * c * (x * |x| - β * x ^ 2) := by ring
      _ = 1 * x ^ 4 + (ρ ^ 2 + c ^ 2 * (1 + β ^ 2) - 2 * ρ * c * β) * x ^ 2 +
            (-(2 * ρ - 2 * c * β)) * |x| ^ 3 + (-2 * c) * x ^ 3 +
            (2 * ρ * c - 2 * c ^ 2 * β) * (x * |x|) := by
            rw [h4eq, hsq, h3eq]; ring
  rw [hexp, integral_lin5 h4 hP.integrable_sq hP.integrable_abs_cube
    hP.integrable_cube hP.integrable_mul_abs, hP.second_moment_one] at hnn
  change 0 ≤ 1 * fourthMoment P + (ρ ^ 2 + c ^ 2 * (1 + β ^ 2) - 2 * ρ * c * β) * 1 +
    (-(2 * ρ - 2 * c * β)) * ρ + (-2 * c) * γ +
    (2 * ρ * c - 2 * c ^ 2 * β) * β at hnn
  have halg : 1 * fourthMoment P + (ρ ^ 2 + c ^ 2 * (1 + β ^ 2) - 2 * ρ * c * β) * 1 +
      (-(2 * ρ - 2 * c * β)) * ρ + (-2 * c) * γ +
      (2 * ρ * c - 2 * c ^ 2 * β) * β =
      fourthMoment P - ρ ^ 2 - δ ^ 2 / (1 - β ^ 2) := by
    have hc : c * (1 - β ^ 2) = δ := div_mul_cancel₀ δ h1mβ2.ne'
    have h1 : 1 * fourthMoment P + (ρ ^ 2 + c ^ 2 * (1 + β ^ 2) - 2 * ρ * c * β) * 1 +
        (-(2 * ρ - 2 * c * β)) * ρ + (-2 * c) * γ +
        (2 * ρ * c - 2 * c ^ 2 * β) * β =
        fourthMoment P - ρ ^ 2 + c * (c * (1 - β ^ 2) - 2 * δ) := by
      dsimp [δ]; ring
    rw [h1, hc]
    dsimp [c]
    field_simp [h1mβ2.ne']
    ring
  linarith

/-! ## Support-dependent `2 × 2` Hankel bounds and `C45` (`j:local:moments`(a)) -/

/-- Local integrability of `x^4` and `|x|^5` on `{x > 0}` follows automatically from
`StandardizedLaw P` (`E|X|^3 < ∞`) and `0 < x → x ≤ r` a.e. -/
theorem StandardizedLaw.integrable_pos_fourth_and_fifth_of_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r : ℝ} (hr : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ r) :
    0 < r ∧
      Integrable (fun x : ℝ => x ^ 4) ((P : Measure ℝ).restrict (Set.Ioi 0)) ∧
      Integrable (fun x : ℝ => |x| ^ 5) ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
  have hr_ae : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)), 0 < x ∧ x ≤ r := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hr] with x hx hpos
    exact ⟨hpos, hx hpos⟩
  have hr_pos : 0 < r := by
    by_contra hnr
    have hr_le : r ≤ 0 := not_lt.mp hnr
    have hfalse : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)), False := by
      filter_upwards [hr_ae] with x hx
      linarith [hx.1, hx.2]
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
    exact (ne_of_gt hP.measure_Ioi_zero_pos) hfalse
  have hi4 : Integrable (fun x : ℝ => x ^ 4) ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
    refine (hP.integrable_abs_cube.restrict.const_mul r).mono' (by fun_prop) ?_
    filter_upwards [hr_ae] with x ⟨hx0, hxr⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hx0]
    calc x ^ 4 = x * x ^ 3 := by ring
      _ ≤ r * x ^ 3 := mul_le_mul_of_nonneg_right hxr (by positivity)
  have hi5 : Integrable (fun x : ℝ => |x| ^ 5) ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
    refine (hP.integrable_abs_cube.restrict.const_mul (r ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [hr_ae] with x ⟨hx0, hxr⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hx0]
    have hx2 : x ^ 2 ≤ r ^ 2 := by nlinarith
    calc x ^ 5 = x ^ 2 * x ^ 3 := by ring
      _ ≤ r ^ 2 * x ^ 3 := mul_le_mul_of_nonneg_right hx2 (by positivity)
  exact ⟨hr_pos, hi4, hi5⟩

/-- **Positive-side `2 × 2` Hankel moment inequalities (`j:local:moments`(a), lines 337–345):**
under `∀ᵐ x ∂P, 0 < x → x ≤ r`, all three `2 × 2` Hankel matrices on `{x > 0}` have
nonnegative entries and nonnegative determinants, so:
- zero diagonals force the corresponding off-diagonals to vanish (omitting division), and
- positive denominators yield the three quotient enclosures for `p_+`, `c_{4,+}`, `c_{5,+}`. -/
theorem StandardizedLaw.pos_hankel_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r : ℝ} (hr : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ r) :
    let p := (P : Measure ℝ).real (Set.Ioi 0)
    let m := halfAbsMean P
    let a := posSecondMoment P
    let b := posThirdMoment P
    let c4 := posFourthMoment P
    let c5 := posFifthMoment P
    0 < r ∧
      (m ≤ r * p ∧ a ≤ r * m ∧ b ≤ r * a ∧ c4 ≤ r * b ∧ c5 ≤ r * c4) ∧
      (r * m - a) ^ 2 ≤ (r * p - m) * (r * a - b) ∧
      (r * a - b) ^ 2 ≤ (r * m - a) * (r * b - c4) ∧
      (r * b - c4) ^ 2 ≤ (r * a - b) * (r * c4 - c5) ∧
      (r * a - b = 0 → r * m - a = 0 ∧ r * b - c4 = 0) ∧
      (r * m - a = 0 → r * a - b = 0) ∧
      (0 < r * a - b → m / r + (r * m - a) ^ 2 / (r * (r * a - b)) ≤ p) ∧
      (0 < r * m - a → c4 ≤ r * b - (r * a - b) ^ 2 / (r * m - a)) ∧
      (0 < r * a - b → c5 ≤ r * c4 - (r * b - c4) ^ 2 / (r * a - b)) := by
  obtain ⟨hr_pos, hi4, hi5⟩ := hP.integrable_pos_fourth_and_fifth_of_le hr
  dsimp only
  set μ := (P : Measure ℝ).restrict (Set.Ioi 0)
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  set m := halfAbsMean P
  set a := posSecondMoment P
  set b := posThirdMoment P
  set c4 := posFourthMoment P
  set c5 := posFifthMoment P
  have hr_ae : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ r := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hr] with x hx hpos
    exact ⟨hpos, hx hpos⟩
  have hp_univ : μ.real Set.univ = p := by
    dsimp [μ, p]
    rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
  have hb_eq : (∫ x, x ^ 3 ∂μ) = b := by
    dsimp [μ, b, posThirdMoment]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]
  have hc5_eq : (∫ x, x ^ 5 ∂μ) = c5 := by
    dsimp [μ, c5, posFifthMoment]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]
  have hi3 : Integrable (fun x : ℝ => x ^ 3) μ := hP.integrable_cube.restrict
  have hi5' : Integrable (fun x : ℝ => x ^ 5) μ := by
    refine hi5.congr ?_
    filter_upwards [hr_ae] with x ⟨hx0, _⟩
    change |x| ^ 5 = x ^ 5; rw [abs_of_pos hx0]
  -- Integral formulas for `x^k * (r - x)` (`k = 0..4`):
  have hI0 : (∫ x, (r - x) ∂μ) = r * p - m := by
    rw [integral_sub (integrable_const r) hP.integrable_id.restrict,
      integral_const, hp_univ, smul_eq_mul]
    dsimp [μ, m, halfAbsMean]; ring
  have hI1 : (∫ x, x * (r - x) ∂μ) = r * m - a := by
    have heq : (fun x : ℝ => x * (r - x)) = fun x : ℝ => r * x - x ^ 2 := by funext x; ring
    rw [heq, integral_sub (hP.integrable_id.restrict.const_mul r) hP.integrable_sq.restrict,
      integral_const_mul]
    rfl
  have hI2 : (∫ x, x ^ 2 * (r - x) ∂μ) = r * a - b := by
    have heq : (fun x : ℝ => x ^ 2 * (r - x)) = fun x : ℝ => r * x ^ 2 - x ^ 3 := by funext x; ring
    rw [heq, integral_sub (hP.integrable_sq.restrict.const_mul r) hi3,
      integral_const_mul, hb_eq]
    rfl
  have hI3 : (∫ x, x ^ 3 * (r - x) ∂μ) = r * b - c4 := by
    have heq : (fun x : ℝ => x ^ 3 * (r - x)) = fun x : ℝ => r * x ^ 3 - x ^ 4 := by funext x; ring
    rw [heq, integral_sub (hi3.const_mul r) hi4, integral_const_mul, hb_eq]
    rfl
  have hI4 : (∫ x, x ^ 4 * (r - x) ∂μ) = r * c4 - c5 := by
    have heq : (fun x : ℝ => x ^ 4 * (r - x)) = fun x : ℝ => r * x ^ 4 - x ^ 5 := by funext x; ring
    rw [heq, integral_sub (hi4.const_mul r) hi5', integral_const_mul, hc5_eq]
    rfl
  -- Integrability of `x^k * (r - x)`:
  have hj0 : Integrable (fun x : ℝ => r - x) μ := (integrable_const r).sub hP.integrable_id.restrict
  have hj1 : Integrable (fun x : ℝ => x * (r - x)) μ := by
    have heq : (fun x : ℝ => x * (r - x)) = fun x : ℝ => r * x - x ^ 2 := by funext x; ring
    rw [heq]; exact (hP.integrable_id.restrict.const_mul r).sub hP.integrable_sq.restrict
  have hj2 : Integrable (fun x : ℝ => x ^ 2 * (r - x)) μ := by
    have heq : (fun x : ℝ => x ^ 2 * (r - x)) = fun x : ℝ => r * x ^ 2 - x ^ 3 := by funext x; ring
    rw [heq]; exact (hP.integrable_sq.restrict.const_mul r).sub hi3
  have hj3 : Integrable (fun x : ℝ => x ^ 3 * (r - x)) μ := by
    have heq : (fun x : ℝ => x ^ 3 * (r - x)) = fun x : ℝ => r * x ^ 3 - x ^ 4 := by funext x; ring
    rw [heq]; exact (hi3.const_mul r).sub hi4
  have hj4 : Integrable (fun x : ℝ => x ^ 4 * (r - x)) μ := by
    have heq : (fun x : ℝ => x ^ 4 * (r - x)) = fun x : ℝ => r * x ^ 4 - x ^ 5 := by funext x; ring
    rw [heq]; exact (hi4.const_mul r).sub hi5'
  -- Nonnegativity of all 5 diagonal moments:
  have hnn0 : 0 ≤ r * p - m := by
    rw [← hI0]
    exact integral_nonneg_of_ae (hr_ae.mono fun _ ⟨_, hxr⟩ => sub_nonneg.mpr hxr)
  have hnn1 : 0 ≤ r * m - a := by
    rw [← hI1]
    exact integral_nonneg_of_ae (hr_ae.mono fun _ ⟨hx0, hxr⟩ => mul_nonneg hx0.le (sub_nonneg.mpr hxr))
  have hnn2 : 0 ≤ r * a - b := by
    rw [← hI2]
    exact integral_nonneg_of_ae (hr_ae.mono fun x ⟨_, hxr⟩ => mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxr))
  have hnn3 : 0 ≤ r * b - c4 := by
    rw [← hI3]
    exact integral_nonneg_of_ae (hr_ae.mono fun x ⟨hx0, hxr⟩ =>
      mul_nonneg (pow_nonneg hx0.le 3) (sub_nonneg.mpr hxr))
  have hnn4 : 0 ≤ r * c4 - c5 := by
    rw [← hI4]
    exact integral_nonneg_of_ae (hr_ae.mono fun x ⟨hx0, hxr⟩ =>
      mul_nonneg (pow_nonneg hx0.le 4) (sub_nonneg.mpr hxr))
  -- Generic `2 × 2` quadratic discriminant lemma `B^2 ≤ A * C`:
  have hdisc : ∀ {A B C : ℝ}, 0 ≤ A → 0 ≤ C →
      (∀ u v : ℝ, 0 ≤ u ^ 2 * A + 2 * u * v * B + v ^ 2 * C) → B ^ 2 ≤ A * C := by
    intro A B C _ hC hquad
    by_cases hC0 : C = 0
    · subst hC0
      by_contra hB
      have hB2 : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (fun h => hB (by linarith))
      have hBne : B ≠ 0 := fun h0 => hB2.ne' (by rw [h0]; norm_num)
      have hq := hquad 1 (-(A + 1) / (2 * B))
      have hsimp : (1 : ℝ) ^ 2 * A + 2 * 1 * (-(A + 1) / (2 * B)) * B +
          (-(A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp [hBne]
        ring
      linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hq := hquad C (-B)
      nlinarith
  have hdet1 : (r * m - a) ^ 2 ≤ (r * p - m) * (r * a - b) := by
    refine hdisc hnn0 hnn2 fun u v => ?_
    have hq : 0 ≤ ∫ x, (r - x) * (u + v * x) ^ 2 ∂μ :=
      integral_nonneg_of_ae (hr_ae.mono fun _ ⟨_, hxr⟩ =>
        mul_nonneg (sub_nonneg.mpr hxr) (sq_nonneg _))
    have hexp : (fun x : ℝ => (r - x) * (u + v * x) ^ 2) =
        fun x : ℝ => u ^ 2 * (r - x) + (2 * u * v) * (x * (r - x)) +
          v ^ 2 * (x ^ 2 * (r - x)) := by funext x; ring
    rw [hexp, integral_lin3 hj0 hj1 hj2, hI0, hI1, hI2] at hq
    linarith
  have hdet2 : (r * a - b) ^ 2 ≤ (r * m - a) * (r * b - c4) := by
    refine hdisc hnn1 hnn3 fun u v => ?_
    have hq : 0 ≤ ∫ x, x * (r - x) * (u + v * x) ^ 2 ∂μ :=
      integral_nonneg_of_ae (hr_ae.mono fun _ ⟨hx0, hxr⟩ =>
        mul_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hxr)) (sq_nonneg _))
    have hexp : (fun x : ℝ => x * (r - x) * (u + v * x) ^ 2) =
        fun x : ℝ => u ^ 2 * (x * (r - x)) + (2 * u * v) * (x ^ 2 * (r - x)) +
          v ^ 2 * (x ^ 3 * (r - x)) := by funext x; ring
    rw [hexp, integral_lin3 hj1 hj2 hj3, hI1, hI2, hI3] at hq
    linarith
  have hdet3 : (r * b - c4) ^ 2 ≤ (r * a - b) * (r * c4 - c5) := by
    refine hdisc hnn2 hnn4 fun u v => ?_
    have hq : 0 ≤ ∫ x, x ^ 2 * (r - x) * (u + v * x) ^ 2 ∂μ :=
      integral_nonneg_of_ae (hr_ae.mono fun x ⟨_, hxr⟩ =>
        mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxr)) (sq_nonneg _))
    have hexp : (fun x : ℝ => x ^ 2 * (r - x) * (u + v * x) ^ 2) =
        fun x : ℝ => u ^ 2 * (x ^ 2 * (r - x)) + (2 * u * v) * (x ^ 3 * (r - x)) +
          v ^ 2 * (x ^ 4 * (r - x)) := by funext x; ring
    rw [hexp, integral_lin3 hj2 hj3 hj4, hI2, hI3, hI4] at hq
    linarith
  refine ⟨hr_pos,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    hdet1, hdet2, hdet3,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    have h1 : (r * m - a) ^ 2 ≤ 0 := by rw [hz, mul_zero] at hdet1; exact hdet1
    have h2 : (r * b - c4) ^ 2 ≤ 0 := by rw [hz, zero_mul] at hdet3; exact hdet3
    exact ⟨sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)),
      sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))⟩
  · intro hz
    have h1 : (r * a - b) ^ 2 ≤ 0 := by rw [hz, zero_mul] at hdet2; exact hdet2
    exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
  · intro hden
    have h1 : (r * m - a) ^ 2 / (r * a - b) ≤ r * p - m :=
      (div_le_iff₀ hden).mpr hdet1
    have h2 : m + (r * m - a) ^ 2 / (r * a - b) ≤ r * p := by linarith
    have h3 : (m + (r * m - a) ^ 2 / (r * a - b)) / r ≤ p :=
      (div_le_iff₀ hr_pos).mpr (by linarith)
    have hrew : (m + (r * m - a) ^ 2 / (r * a - b)) / r =
        m / r + (r * m - a) ^ 2 / (r * (r * a - b)) := by
      field_simp [hr_pos.ne', hden.ne']
    rwa [hrew] at h3
  · intro hden
    have h1 : (r * a - b) ^ 2 / (r * m - a) ≤ r * b - c4 :=
      (div_le_iff₀ hden).mpr (by linarith [hdet2])
    linarith
  · intro hden
    have h1 : (r * b - c4) ^ 2 / (r * a - b) ≤ r * c4 - c5 :=
      (div_le_iff₀ hden).mpr (by linarith [hdet3])
    linarith

/-- **Negative-side `2 × 2` Hankel moment inequalities (`j:local:moments`(a), lines 337–345):**
under `∀ᵐ x ∂P, x < 0 → -x ≤ r`, obtained by exact reflection of `pos_hankel_bounds`
without losing zero atoms. -/
theorem StandardizedLaw.neg_hankel_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r : ℝ} (hr : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ r) :
    let p := (P : Measure ℝ).real (Set.Iio 0)
    let m := halfAbsMean P
    let a := negSecondMoment P
    let b := negThirdMoment P
    let c4 := negFourthMoment P
    let c5 := negFifthMoment P
    0 < r ∧
      (m ≤ r * p ∧ a ≤ r * m ∧ b ≤ r * a ∧ c4 ≤ r * b ∧ c5 ≤ r * c4) ∧
      (r * m - a) ^ 2 ≤ (r * p - m) * (r * a - b) ∧
      (r * a - b) ^ 2 ≤ (r * m - a) * (r * b - c4) ∧
      (r * b - c4) ^ 2 ≤ (r * a - b) * (r * c4 - c5) ∧
      (r * a - b = 0 → r * m - a = 0 ∧ r * b - c4 = 0) ∧
      (r * m - a = 0 → r * a - b = 0) ∧
      (0 < r * a - b → m / r + (r * m - a) ^ 2 / (r * (r * a - b)) ≤ p) ∧
      (0 < r * m - a → c4 ≤ r * b - (r * a - b) ^ 2 / (r * m - a)) ∧
      (0 < r * a - b → c5 ≤ r * c4 - (r * b - c4) ^ 2 / (r * a - b)) := by
  have hm_set : MeasurableSet {x : ℝ | 0 < x → x ≤ r} := by
    have heq : {x : ℝ | 0 < x → x ≤ r} = (Set.Ioi (0 : ℝ))ᶜ ∪ Set.Iic r := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iic,
        imp_iff_not_or]
    rw [heq]
    exact measurableSet_Ioi.compl.union measurableSet_Iic
  have href_supp : ∀ᵐ x ∂(reflectedLaw P : Measure ℝ), 0 < x → x ≤ r := by
    rw [reflectedLaw_coe, ae_map_iff (show AEMeasurable (fun x : ℝ => -x) (P : Measure ℝ) by fun_prop) hm_set]
    filter_upwards [hr] with x hx hnx
    exact hx (neg_pos.mp hnx)
  have h := hP.reflected.pos_hankel_bounds href_supp
  dsimp only at h ⊢
  rwa [measureReal_Ioi_reflectedLaw, hP.halfAbsMean_reflectedLaw,
    posSecondMoment_reflectedLaw, posThirdMoment_reflectedLaw,
    posFourthMoment_reflectedLaw, posFifthMoment_reflectedLaw] at h

/-- For every standardized law with `|X| ≤ R` a.e., `1 ≤ ρ ≤ R` (in particular `1 ≤ R`). -/
theorem StandardizedLaw.one_le_support_radius {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    1 ≤ R := by
  have hR_nn : 0 ≤ R := by
    by_contra hlt
    have hfalse : ∀ᵐ x ∂(P : Measure ℝ), False := by
      filter_upwards [hR] with x hx
      linarith [abs_nonneg x, hx, not_le.mp hlt]
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
    exact (IsProbabilityMeasure.ne_zero (P : Measure ℝ)) hfalse
  have hle : (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) ≤ ∫ _ : ℝ, R ^ 2 ∂(P : Measure ℝ) := by
    refine integral_mono_ae hP.integrable_sq (integrable_const (R ^ 2)) ?_
    filter_upwards [hR] with x hx
    nlinarith [sq_abs x, abs_nonneg x]
  rw [hP.second_moment_one, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  nlinarith

/-- **Certified linear `m` upper bound (`C45`, `CERT-ATLAS-A1-LINEAR-M`, lines 346–348):**
under `|X| ≤ R` a.e. and `0 < a`,
`2 * m ≤ (R - ρ + 2 * a + R * a^2) / (a * (2 * R + a))`. -/
theorem StandardizedLaw.two_mul_halfAbsMean_le_linearM {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R a : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (ha : 0 < a) :
    2 * halfAbsMean P ≤
      (R - thirdAbsoluteMoment P + 2 * a + R * a ^ 2) / (a * (2 * R + a)) := by
  have hR1 : 1 ≤ R := hP.one_le_support_radius hR
  have hden : 0 < a * (2 * R + a) := by positivity
  rw [le_div_iff₀ hden]
  have hnn : 0 ≤ ∫ x : ℝ,
      ((-1 : ℝ) * |x| ^ 3 + (R + 2 * a) * x ^ 2 + (-(a * (2 * R + a))) * |x| +
        (R * a ^ 2) * (1 : ℝ)) ∂(P : Measure ℝ) := by
    refine integral_nonneg_of_ae (hR.mono fun x hx => ?_)
    have h := certAtlasA1LinearM_nonneg a hx
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    rw [hsq] at h
    show (0 : ℝ) ≤ _
    linarith
  rw [integral_lin4 hP.integrable_abs_cube hP.integrable_sq hP.integrable_abs (integrable_const 1),
    integral_const, probReal_univ, smul_eq_mul, mul_one, hP.second_moment_one,
    hP.integral_abs_eq_two_mul_halfAbsMean] at hnn
  change 0 ≤ (-1) * thirdAbsoluteMoment P + (R + 2 * a) * 1 +
    (-(a * (2 * R + a))) * (2 * halfAbsMean P) + R * a ^ 2 * 1 at hnn
  linarith

/-! ## Three alternative cubic losses (`j:local:ext:weighted-cubic-loss`, lines 350–372) -/

/-- First cubic loss `L_1 = (ρ + γ) (δ_+)^2 / (8 (1 + β)^2) + (ρ - γ) ((-δ)_+)^2 / (8 (1 - β)^2)`
with `δ = γ - ρ * β` (`j:local:ext:weighted-cubic-loss`). -/
def cubicLoss1 (rho beta gamma : ℝ) : ℝ :=
  let δ := gamma - rho * beta
  (rho + gamma) * (max δ 0) ^ 2 / (8 * (1 + beta) ^ 2) +
    (rho - gamma) * (max (-δ) 0) ^ 2 / (8 * (1 - beta) ^ 2)

/-- Second cubic loss `L_2 = (γ - ρ * β)^4 / (4 ρ (1 - β^2)^2)` (`j:local:ext:weighted-cubic-loss`). -/
def cubicLoss2 (rho beta gamma : ℝ) : ℝ :=
  (gamma - rho * beta) ^ 4 / (4 * rho * (1 - beta ^ 2) ^ 2)

/-- Third cubic loss `L_3 = (γ - ρ * β)^2 / (8 m)` (`j:local:ext:weighted-cubic-loss`). -/
def cubicLoss3 (m rho beta gamma : ℝ) : ℝ :=
  (gamma - rho * beta) ^ 2 / (8 * m)

/-- First cubic-loss bound `(ρ / 2) μ_4 - (1 / 4) η_5 ≤ ρ^3 / 4 - L_1`. -/
theorem StandardizedLaw.cubic_moment_gap_le_loss1 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    (thirdAbsoluteMoment P / 2) * fourthMoment P - (1 / 4) * fifthAbsoluteMoment P ≤
      thirdAbsoluteMoment P ^ 3 / 4 -
        cubicLoss1 (thirdAbsoluteMoment P) (signedSecondMoment P) (thirdSignedMoment P) := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_abs_fifth h5
  have hpos_class : ∀ {Q : ProbabilityMeasure ℝ}, StandardizedLaw Q →
      Integrable (fun x : ℝ => |x| ^ 5) (Q : Measure ℝ) →
      (thirdAbsoluteMoment Q / 2) * posFourthMoment Q - (1 / 4) * posFifthMoment Q ≤
        (thirdAbsoluteMoment Q ^ 2 / 4) * posThirdMoment Q -
          (thirdAbsoluteMoment Q + thirdSignedMoment Q) *
            (max (thirdSignedMoment Q - thirdAbsoluteMoment Q * signedSecondMoment Q) 0) ^ 2 /
              (8 * (1 + signedSecondMoment Q) ^ 2) := by
    intro Q hQ h5Q
    have h4Q : Integrable (fun x : ℝ => x ^ 4) (Q : Measure ℝ) :=
      integrable_fourth_of_abs_fifth h5Q
    set a := posSecondMoment Q
    set b := posThirdMoment Q
    set c := posFourthMoment Q
    set f := posFifthMoment Q
    set ρ := thirdAbsoluteMoment Q
    set β := signedSecondMoment Q
    set γ := thirdSignedMoment Q
    have ha_pos : 0 < a := hQ.pos_and_neg_secondMoment_pos.1
    have hb_pos : 0 < b := hQ.pos_and_neg_thirdMoment_pos.1
    have hbc : b ^ 2 ≤ a * c := by
      have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * (a * |x| - b) ^ 2 ∂(Q : Measure ℝ) :=
        integral_nonneg fun x => mul_nonneg (sq_nonneg x) (sq_nonneg _)
      have hexp : (fun x : ℝ => x ^ 2 * (a * |x| - b) ^ 2) =
          fun x : ℝ => a ^ 2 * x ^ 4 + (-2 * a * b) * |x| ^ 3 + b ^ 2 * x ^ 2 := by
        funext x
        have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
        have h3x : x ^ 2 * |x| = |x| ^ 3 := by rw [← hsq]; ring
        calc x ^ 2 * (a * |x| - b) ^ 2
            = a ^ 2 * (x ^ 2 * |x| ^ 2) + (-2 * a * b) * (x ^ 2 * |x|) + b ^ 2 * x ^ 2 := by ring
          _ = a ^ 2 * x ^ 4 + (-2 * a * b) * |x| ^ 3 + b ^ 2 * x ^ 2 := by
              rw [h3x, hsq]; ring
      rw [hexp, integral_lin3 h4Q.restrict hQ.integrable_abs_cube.restrict
        hQ.integrable_sq.restrict] at hnn
      change 0 ≤ a ^ 2 * c + (-2 * a * b) * b + b ^ 2 * a at hnn
      have hfac : a ^ 2 * c + (-2 * a * b) * b + b ^ 2 * a = a * (a * c - b ^ 2) := by ring
      rw [hfac] at hnn
      linarith [nonneg_of_mul_nonneg_right hnn ha_pos]
    have hcf : c ^ 2 ≤ b * f := by
      have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), |x| ^ 3 * (b * |x| - c) ^ 2 ∂(Q : Measure ℝ) :=
        integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _)
      have hexp : (fun x : ℝ => |x| ^ 3 * (b * |x| - c) ^ 2) =
          fun x : ℝ => b ^ 2 * |x| ^ 5 + (-2 * b * c) * x ^ 4 + c ^ 2 * |x| ^ 3 := by
        funext x
        have h4x : |x| ^ 4 = x ^ 4 := by
          calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
            _ = x ^ 4 := by rw [sq_abs]; ring
        calc |x| ^ 3 * (b * |x| - c) ^ 2
            = b ^ 2 * |x| ^ 5 + (-2 * b * c) * |x| ^ 4 + c ^ 2 * |x| ^ 3 := by ring
          _ = b ^ 2 * |x| ^ 5 + (-2 * b * c) * x ^ 4 + c ^ 2 * |x| ^ 3 := by rw [h4x]
      rw [hexp, integral_lin3 h5Q.restrict h4Q.restrict hQ.integrable_abs_cube.restrict] at hnn
      change 0 ≤ b ^ 2 * f + (-2 * b * c) * c + c ^ 2 * b at hnn
      have hfac : b ^ 2 * f + (-2 * b * c) * c + c ^ 2 * b = b * (b * f - c ^ 2) := by ring
      rw [hfac] at hnn
      linarith [nonneg_of_mul_nonneg_right hnn hb_pos]
    have hf_ge : c ^ 2 / b ≤ f := (div_le_iff₀ hb_pos).mpr (by linarith)
    have hstep1 : (ρ / 2) * c - (1 / 4) * f ≤ (ρ ^ 2 / 4) * b - (c - ρ * b) ^ 2 / (4 * b) := by
      have hid : (ρ / 2) * c - (1 / 4) * (c ^ 2 / b) =
          (ρ ^ 2 / 4) * b - (c - ρ * b) ^ 2 / (4 * b) := by
        field_simp [hb_pos.ne']; ring
      linarith
    have hc_ge : b ^ 2 / a ≤ c := (div_le_iff₀ ha_pos).mpr (by linarith)
    have hba : b - ρ * a = (γ - ρ * β) / 2 := by
      dsimp [a, b, ρ, β, γ]
      rw [posSecondMoment_eq hQ, posThirdMoment_eq hQ]
      ring
    have hsq_ge : b ^ 2 * (max (γ - ρ * β) 0) ^ 2 / (4 * a ^ 2) ≤ (c - ρ * b) ^ 2 := by
      by_cases hδ : 0 ≤ γ - ρ * β
      · rw [max_eq_left hδ]
        have hlow : b * (γ - ρ * β) / (2 * a) ≤ c - ρ * b := by
          calc b * (γ - ρ * β) / (2 * a)
              = b * (b - ρ * a) / a := by rw [hba]; ring
            _ = b ^ 2 / a - ρ * b := by field_simp [ha_pos.ne']
            _ ≤ c - ρ * b := by linarith
        have hlow_nn : 0 ≤ b * (γ - ρ * β) / (2 * a) := by positivity
        have hsq : (b * (γ - ρ * β) / (2 * a)) ^ 2 ≤ (c - ρ * b) ^ 2 := by nlinarith
        have hrew : (b * (γ - ρ * β) / (2 * a)) ^ 2 =
            b ^ 2 * (γ - ρ * β) ^ 2 / (4 * a ^ 2) := by ring
        rwa [hrew] at hsq
      · rw [max_eq_right (not_le.mp hδ).le]
        norm_num
        exact sq_nonneg _
    have hdiv_ge : (ρ + γ) * (max (γ - ρ * β) 0) ^ 2 / (8 * (1 + β) ^ 2) ≤
        (c - ρ * b) ^ 2 / (4 * b) := by
      have h1 : b ^ 2 * (max (γ - ρ * β) 0) ^ 2 / (4 * a ^ 2) / (4 * b) ≤
          (c - ρ * b) ^ 2 / (4 * b) :=
        div_le_div_of_nonneg_right hsq_ge (by positivity)
      have hrew : b ^ 2 * (max (γ - ρ * β) 0) ^ 2 / (4 * a ^ 2) / (4 * b) =
          (ρ + γ) * (max (γ - ρ * β) 0) ^ 2 / (8 * (1 + β) ^ 2) := by
        have ha_eq : a = (1 + β) / 2 := posSecondMoment_eq hQ
        have hb_eq' : b = (ρ + γ) / 2 := posThirdMoment_eq hQ
        have h1p : 1 + β ≠ 0 := by linarith [ha_pos, ha_eq]
        rw [ha_eq]
        field_simp [hb_pos.ne', h1p]
        rw [hb_eq']
        ring
      rwa [hrew] at h1
    linarith
  have h5_ref : Integrable (fun x : ℝ => |x| ^ 5) (reflectedLaw P : Measure ℝ) := by
    rw [reflectedLaw_coe]
    apply (integrable_map_measure (g := fun x : ℝ => |x| ^ 5) (by fun_prop)
      (show AEMeasurable (fun x : ℝ => -x) (P : Measure ℝ) by fun_prop)).2
    simpa only [Function.comp_def, abs_neg] using h5
  have hp_side := hpos_class hP h5
  have hn_side := hpos_class hP.reflected h5_ref
  rw [thirdAbsoluteMoment_reflectedLaw, signedSecondMoment_reflectedLaw,
    thirdSignedMoment_reflectedLaw, posFourthMoment_reflectedLaw,
    posFifthMoment_reflectedLaw, posThirdMoment_reflectedLaw] at hn_side
  have hc_sum := posFourthMoment_add_negFourthMoment h4
  have hf_sum := posFifthMoment_add_negFifthMoment h5
  have hb_sum := posThirdMoment_add_negThirdMoment hP
  unfold cubicLoss1
  dsimp only
  have h1 : thirdAbsoluteMoment P + -thirdSignedMoment P =
      thirdAbsoluteMoment P - thirdSignedMoment P := by ring
  have h2 : -thirdSignedMoment P - thirdAbsoluteMoment P * -signedSecondMoment P =
      -(thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) := by ring
  have h3 : 1 + -signedSecondMoment P = 1 - signedSecondMoment P := by ring
  rw [h1, h2, h3] at hn_side
  have hsum_c : (thirdAbsoluteMoment P / 2) * posFourthMoment P +
      (thirdAbsoluteMoment P / 2) * negFourthMoment P =
      (thirdAbsoluteMoment P / 2) * fourthMoment P := by
    rw [← mul_add, hc_sum]
  have hsum_b : (thirdAbsoluteMoment P ^ 2 / 4) * posThirdMoment P +
      (thirdAbsoluteMoment P ^ 2 / 4) * negThirdMoment P =
      thirdAbsoluteMoment P ^ 3 / 4 := by
    rw [← mul_add, hb_sum]; ring
  linarith

/-- Second cubic-loss bound `(ρ / 2) μ_4 - (1 / 4) η_5 ≤ ρ^3 / 4 - L_2`. -/
theorem StandardizedLaw.cubic_moment_gap_le_loss2 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    (thirdAbsoluteMoment P / 2) * fourthMoment P - (1 / 4) * fifthAbsoluteMoment P ≤
      thirdAbsoluteMoment P ^ 3 / 4 -
        cubicLoss2 (thirdAbsoluteMoment P) (signedSecondMoment P) (thirdSignedMoment P) := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_abs_fifth h5
  set ρ := thirdAbsoluteMoment P
  set μ4 := fourthMoment P
  set η5 := fifthAbsoluteMoment P
  have hρ_pos : 0 < ρ := hP.thirdAbsoluteMoment_pos
  have hcs : μ4 ^ 2 ≤ ρ * η5 := by
    have hnn : 0 ≤ ∫ x : ℝ, |x| ^ 3 * (ρ * |x| - μ4) ^ 2 ∂(P : Measure ℝ) :=
      integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hexp : (fun x : ℝ => |x| ^ 3 * (ρ * |x| - μ4) ^ 2) =
        fun x : ℝ => ρ ^ 2 * |x| ^ 5 + (-2 * ρ * μ4) * x ^ 4 + μ4 ^ 2 * |x| ^ 3 := by
      funext x
      have h4x : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = x ^ 4 := by rw [sq_abs]; ring
      calc |x| ^ 3 * (ρ * |x| - μ4) ^ 2
          = ρ ^ 2 * |x| ^ 5 + (-2 * ρ * μ4) * |x| ^ 4 + μ4 ^ 2 * |x| ^ 3 := by ring
        _ = ρ ^ 2 * |x| ^ 5 + (-2 * ρ * μ4) * x ^ 4 + μ4 ^ 2 * |x| ^ 3 := by rw [h4x]
    rw [hexp, integral_lin3 h5 h4 hP.integrable_abs_cube] at hnn
    change 0 ≤ ρ ^ 2 * η5 + (-2 * ρ * μ4) * μ4 + μ4 ^ 2 * ρ at hnn
    have hfac : ρ ^ 2 * η5 + (-2 * ρ * μ4) * μ4 + μ4 ^ 2 * ρ = ρ * (ρ * η5 - μ4 ^ 2) := by ring
    rw [hfac] at hnn
    linarith [nonneg_of_mul_nonneg_right hnn hρ_pos]
  have hη_ge : μ4 ^ 2 / ρ ≤ η5 := (div_le_iff₀ hρ_pos).mpr (by linarith)
  have hstep1 : (ρ / 2) * μ4 - (1 / 4) * η5 ≤ ρ ^ 3 / 4 - (μ4 - ρ ^ 2) ^ 2 / (4 * ρ) := by
    have hid : (ρ / 2) * μ4 - (1 / 4) * (μ4 ^ 2 / ρ) =
        ρ ^ 3 / 4 - (μ4 - ρ ^ 2) ^ 2 / (4 * ρ) := by
      field_simp [hρ_pos.ne']; ring
    linarith
  have hgram := hP.fourthMoment_ge_gram_projection h4
  have hβ_lt := hP.abs_signedSecondMoment_lt_one
  have h1mβ2 : 0 < 1 - signedSecondMoment P ^ 2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  have hlow : (thirdSignedMoment P - ρ * signedSecondMoment P) ^ 2 /
      (1 - signedSecondMoment P ^ 2) ≤ μ4 - ρ ^ 2 := by linarith
  have hlow_nn : 0 ≤ (thirdSignedMoment P - ρ * signedSecondMoment P) ^ 2 /
      (1 - signedSecondMoment P ^ 2) := by positivity
  have hsq : ((thirdSignedMoment P - ρ * signedSecondMoment P) ^ 2 /
      (1 - signedSecondMoment P ^ 2)) ^ 2 ≤ (μ4 - ρ ^ 2) ^ 2 := by nlinarith
  have hdiv : cubicLoss2 ρ (signedSecondMoment P) (thirdSignedMoment P) ≤
      (μ4 - ρ ^ 2) ^ 2 / (4 * ρ) := by
    have h1 := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 4 * ρ)
    have hrew : ((thirdSignedMoment P - ρ * signedSecondMoment P) ^ 2 /
        (1 - signedSecondMoment P ^ 2)) ^ 2 / (4 * ρ) =
        cubicLoss2 ρ (signedSecondMoment P) (thirdSignedMoment P) := by
      unfold cubicLoss2
      field_simp [h1mβ2.ne', hρ_pos.ne']
    rwa [hrew] at h1
  linarith

/-- Third cubic-loss bound `(ρ / 2) μ_4 - (1 / 4) η_5 ≤ ρ^3 / 4 - L_3`. -/
theorem StandardizedLaw.cubic_moment_gap_le_loss3 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    (thirdAbsoluteMoment P / 2) * fourthMoment P - (1 / 4) * fifthAbsoluteMoment P ≤
      thirdAbsoluteMoment P ^ 3 / 4 -
        cubicLoss3 (halfAbsMean P) (thirdAbsoluteMoment P)
          (signedSecondMoment P) (thirdSignedMoment P) := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_abs_fifth h5
  set m := halfAbsMean P
  set ρ := thirdAbsoluteMoment P
  set β := signedSecondMoment P
  set γ := thirdSignedMoment P
  set δ := γ - ρ * β
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  set t := δ / (2 * m)
  have hnn : 0 ≤ ∫ x : ℝ,
      ((1 : ℝ) * |x| ^ 5 + (-2 * ρ) * x ^ 4 + ρ ^ 2 * |x| ^ 3 +
        (-2 * t) * x ^ 3 + (2 * t * ρ) * (x * |x|) + t ^ 2 * |x|) ∂(P : Measure ℝ) := by
    refine integral_nonneg fun x => ?_
    show (0 : ℝ) ≤ _
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      have hid : (1 : ℝ) * x ^ 5 + (-2 * ρ) * x ^ 4 + ρ ^ 2 * x ^ 3 +
          (-2 * t) * x ^ 3 + (2 * t * ρ) * (x * x) + t ^ 2 * x =
          x * (x ^ 2 - ρ * x - t) ^ 2 := by ring
      rw [hid]
      exact mul_nonneg hx (sq_nonneg _)
    · rw [abs_of_neg (not_le.mp hx)]
      have hid : (1 : ℝ) * (-x) ^ 5 + (-2 * ρ) * x ^ 4 + ρ ^ 2 * (-x) ^ 3 +
          (-2 * t) * x ^ 3 + (2 * t * ρ) * (x * -x) + t ^ 2 * -x =
          (-x) * (x ^ 2 + ρ * x + t) ^ 2 := by ring
      rw [hid]
      exact mul_nonneg (by linarith [not_le.mp hx]) (sq_nonneg _)
  have hi5_sub : Integrable (fun x : ℝ =>
      (1 : ℝ) * |x| ^ 5 + (-2 * ρ) * x ^ 4 + ρ ^ 2 * |x| ^ 3 +
        (-2 * t) * x ^ 3 + (2 * t * ρ) * (x * |x|)) (P : Measure ℝ) :=
    ((((h5.const_mul 1).add (h4.const_mul (-2 * ρ))).add
      (hP.integrable_abs_cube.const_mul (ρ ^ 2))).add
      (hP.integrable_cube.const_mul (-2 * t))).add
      (hP.integrable_mul_abs.const_mul (2 * t * ρ))
  rw [integral_add hi5_sub (hP.integrable_abs.const_mul (t ^ 2)),
    integral_lin5 h5 h4 hP.integrable_abs_cube hP.integrable_cube hP.integrable_mul_abs,
    integral_const_mul, hP.integral_abs_eq_two_mul_halfAbsMean] at hnn
  change 0 ≤ 1 * fifthAbsoluteMoment P + (-2 * ρ) * fourthMoment P + ρ ^ 2 * ρ +
    (-2 * t) * γ + (2 * t * ρ) * β + t ^ 2 * (2 * m) at hnn
  have halg : 1 * fifthAbsoluteMoment P + (-2 * ρ) * fourthMoment P + ρ ^ 2 * ρ +
      (-2 * t) * γ + (2 * t * ρ) * β + t ^ 2 * (2 * m) =
      fifthAbsoluteMoment P - 2 * ρ * fourthMoment P + ρ ^ 3 - δ ^ 2 / (2 * m) := by
    dsimp [t, δ]
    field_simp [hm_pos.ne']
    ring
  rw [halg] at hnn
  unfold cubicLoss3
  have hdiv : δ ^ 2 / (8 * m) = (δ ^ 2 / (2 * m)) / 4 := by ring
  linarith

/-- **Combined cubic-loss theorem (`j:local:ext:weighted-cubic-loss`, lines 358–361):**
for every standardized law with finite fifth absolute moment,
`(ρ / 2) μ_4 - (1 / 4) η_5 ≤ ρ^3 / 4 - max{L_1, L_2, L_3}`. -/
theorem StandardizedLaw.cubic_moment_gap_le_max_losses {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    (thirdAbsoluteMoment P / 2) * fourthMoment P - (1 / 4) * fifthAbsoluteMoment P ≤
      thirdAbsoluteMoment P ^ 3 / 4 -
        max (cubicLoss1 (thirdAbsoluteMoment P) (signedSecondMoment P) (thirdSignedMoment P))
          (max (cubicLoss2 (thirdAbsoluteMoment P) (signedSecondMoment P) (thirdSignedMoment P))
            (cubicLoss3 (halfAbsMean P) (thirdAbsoluteMoment P)
              (signedSecondMoment P) (thirdSignedMoment P))) := by
  have h1 := hP.cubic_moment_gap_le_loss1 h5
  have h2 := hP.cubic_moment_gap_le_loss2 h5
  have h3 := hP.cubic_moment_gap_le_loss3 h5
  have hm : max (cubicLoss1 (thirdAbsoluteMoment P) (signedSecondMoment P) (thirdSignedMoment P))
      (max (cubicLoss2 (thirdAbsoluteMoment P) (signedSecondMoment P) (thirdSignedMoment P))
        (cubicLoss3 (halfAbsMean P) (thirdAbsoluteMoment P)
          (signedSecondMoment P) (thirdSignedMoment P))) ≤
      thirdAbsoluteMoment P ^ 3 / 4 -
        ((thirdAbsoluteMoment P / 2) * fourthMoment P - (1 / 4) * fifthAbsoluteMoment P) :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

/-! ## Opposite-sign conditional variance (`j:local:moments`(b), lines 377–380) -/

/-- Closed-form opposite-sign conditional variance expression
`(1 + 4 m^2 + β) / (2 p) + (1 + 4 m^2 - β) / (2 (1 - p))` (`sections/acquisition.tex`, line 379). -/
def oppSignCondVarFormula (m beta p : ℝ) : ℝ :=
  (1 + 4 * m ^ 2 + beta) / (2 * p) + (1 + 4 * m ^ 2 - beta) / (2 * (1 - p))

/-- Helper: integrability of `(x, y) ↦ (x - y)^2` under `(P : Measure ℝ).prod (P : Measure ℝ)`. -/
private theorem StandardizedLaw.integrable_sub_sq_prod {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) ((P : Measure ℝ).prod (P : Measure ℝ)) := by
  have hexp : (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) =
      fun z : ℝ × ℝ => 1 * (z.1 ^ 2 * (1 : ℝ)) + (-2) * (z.1 * z.2) + 1 * ((1 : ℝ) * z.2 ^ 2) := by
    funext z; ring
  rw [hexp]
  exact (((hP.integrable_sq.mul_prod (integrable_const 1)).const_mul 1).add
    ((hP.integrable_id.mul_prod hP.integrable_id).const_mul (-2))).add
    (((integrable_const 1).mul_prod hP.integrable_sq).const_mul 1)

/-- Helper: integral of `(x - y)^2` on a product rectangle `s ×ˢ t` under `P.prod P`. -/
private theorem StandardizedLaw.integral_sub_sq_prod_rect {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (s t : Set ℝ) :
    (∫ z in s ×ˢ t, (z.1 - z.2) ^ 2 ∂((P : Measure ℝ).prod (P : Measure ℝ))) =
      (∫ x in s, x ^ 2 ∂(P : Measure ℝ)) * (P : Measure ℝ).real t -
        2 * (∫ x in s, x ∂(P : Measure ℝ)) * (∫ y in t, y ∂(P : Measure ℝ)) +
        (P : Measure ℝ).real s * (∫ y in t, y ^ 2 ∂(P : Measure ℝ)) := by
  rw [← Measure.prod_restrict s t]
  set μs := (P : Measure ℝ).restrict s
  set μt := (P : Measure ℝ).restrict t
  have hs_real : μs.real Set.univ = (P : Measure ℝ).real s := by
    dsimp [μs]; rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
  have ht_real : μt.real Set.univ = (P : Measure ℝ).real t := by
    dsimp [μt]; rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
  have hexp : (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) =
      fun z : ℝ × ℝ => 1 * (z.1 ^ 2 * (1 : ℝ)) + (-2) * (z.1 * z.2) + 1 * ((1 : ℝ) * z.2 ^ 2) := by
    funext z; ring
  have hi1 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 * (1 : ℝ)) (μs.prod μt) :=
    hP.integrable_sq.restrict.mul_prod (integrable_const 1)
  have hi2 : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (μs.prod μt) :=
    hP.integrable_id.restrict.mul_prod hP.integrable_id.restrict
  have hi3 : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * z.2 ^ 2) (μs.prod μt) :=
    (integrable_const 1).mul_prod hP.integrable_sq.restrict
  rw [hexp, integral_lin3 hi1 hi2 hi3,
    integral_prod_mul (fun x => x ^ 2) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun x => x) (fun y => y),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun y => y ^ 2),
    integral_const, integral_const, hs_real, ht_real,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  ring

/-- **Exact strict opposite-sign conditional variance (`{X X' < 0}`, zero atoms allowed):**
for **every** `StandardizedLaw P` (even when `P({0}) > 0`),
`E[(X - X')^2 | X X' < 0] = (1 + β)/(2 p_+) + (1 - β)/(2 p_-) + 2 m^2 / (p_+ p_-)`
where `p_+ = P(X > 0) > 0` and `p_- = P(X < 0) > 0`. -/
theorem StandardizedLaw.strict_oppSign_cond_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    let Q := (P : Measure ℝ).prod (P : Measure ℝ)
    let E := {z : ℝ × ℝ | z.1 * z.2 < 0}
    let p_pos := (P : Measure ℝ).real (Set.Ioi 0)
    let p_neg := (P : Measure ℝ).real (Set.Iio 0)
    0 < Q.real E ∧
      (∫ z in E, (z.1 - z.2) ^ 2 ∂Q) / Q.real E =
        (1 + signedSecondMoment P) / (2 * p_pos) +
          (1 - signedSecondMoment P) / (2 * p_neg) +
          2 * halfAbsMean P ^ 2 / (p_pos * p_neg) := by
  dsimp only
  set Q := (P : Measure ℝ).prod (P : Measure ℝ)
  set p_pos := (P : Measure ℝ).real (Set.Ioi 0)
  set p_neg := (P : Measure ℝ).real (Set.Iio 0)
  have hp_pos : 0 < p_pos := hP.real_positive_weight_mem_Ioo.1
  have hp_neg : 0 < p_neg :=
    ENNReal.toReal_pos (ne_of_gt hP.measure_Iio_zero_pos) (measure_ne_top _ _)
  have hE_eq : {z : ℝ × ℝ | z.1 * z.2 < 0} =
      (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) ∪ (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio,
      mul_neg_iff]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ))
      (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 => lt_asymm hx1.1 hx2.1
  have hm2 : MeasurableSet (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Iio.prod measurableSet_Ioi
  have hQ_mass : Q.real {z : ℝ × ℝ | z.1 * z.2 < 0} = 2 * p_pos * p_neg := by
    rw [hE_eq, measureReal_union hdisj hm2]
    dsimp [Q, Measure.real]
    rw [Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]
    change p_pos * p_neg + p_neg * p_pos = 2 * p_pos * p_neg
    ring
  have hQ_pos : 0 < Q.real {z : ℝ × ℝ | z.1 * z.2 < 0} := by
    rw [hQ_mass]; positivity
  refine ⟨hQ_pos, ?_⟩
  have hint_neg : (∫ y in Set.Iio (0 : ℝ), y ∂(P : Measure ℝ)) = -halfAbsMean P := by
    have h := hP.integral_neg_Iio_eq_halfAbsMean
    rw [integral_neg] at h
    linarith
  rw [hQ_mass, hE_eq, setIntegral_union hdisj hm2 hP.integrable_sub_sq_prod.integrableOn
    hP.integrable_sub_sq_prod.integrableOn,
    hP.integral_sub_sq_prod_rect (Set.Ioi 0) (Set.Iio 0),
    hP.integral_sub_sq_prod_rect (Set.Iio 0) (Set.Ioi 0),
    hint_neg]
  change (posSecondMoment P * p_neg - 2 * halfAbsMean P * (-halfAbsMean P) +
      p_pos * negSecondMoment P +
      (negSecondMoment P * p_pos - 2 * (-halfAbsMean P) * halfAbsMean P +
        p_neg * posSecondMoment P)) / (2 * p_pos * p_neg) = _
  rw [posSecondMoment_eq hP, negSecondMoment_eq hP]
  field_simp [hp_pos.ne', hp_neg.ne']
  ring

/-- **Strict `{X X' < 0}` conditional variance under `P({0}) = 0` (`j:local:moments`(b), line 379):**
when `(P : Measure ℝ) {0} = 0`, `p_- = 1 - p_+` and
`E[(X - X')^2 | X X' < 0] = (1 + 4 m^2 + β)/(2 p) + (1 + 4 m^2 - β)/(2 (1 - p))`. -/
theorem StandardizedLaw.strict_oppSign_cond_sq_of_no_zero_atom {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0) :
    let Q := (P : Measure ℝ).prod (P : Measure ℝ)
    let E := {z : ℝ × ℝ | z.1 * z.2 < 0}
    let p := (P : Measure ℝ).real (Set.Ioi 0)
    (∫ z in E, (z.1 - z.2) ^ 2 ∂Q) / Q.real E =
      oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p := by
  dsimp only
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := hP.real_positive_weight_mem_Ioo
  have hp_pos : 0 < p := hp_ioo.1
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
  have hp_neg : (P : Measure ℝ).real (Set.Iio 0) = 1 - p := by
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iio 0 ∪ ({0} : Set ℝ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Ioi, Set.mem_union, Set.mem_Iio,
        Set.mem_singleton_iff]
      constructor
      · intro h; exact lt_or_eq_of_le (not_lt.mp h)
      · rintro (h | rfl) <;> linarith
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr (by simp)
    have h0_real : (P : Measure ℝ).real ({0} : Set ℝ) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hq : (P : Measure ℝ).real (Set.Ioi 0)ᶜ = 1 - p := by
      rw [measureReal_compl measurableSet_Ioi, probReal_univ]
    rw [hcompl, measureReal_union hdisj (measurableSet_singleton 0), h0_real, add_zero] at hq
    exact hq
  have hstrict := hP.strict_oppSign_cond_sq.2
  rw [hstrict, hp_neg]
  change (1 + signedSecondMoment P) / (2 * p) + (1 - signedSecondMoment P) / (2 * (1 - p)) +
      2 * halfAbsMean P ^ 2 / (p * (1 - p)) =
    oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p
  unfold oppSignCondVarFormula
  field_simp [hp_pos.ne', h1mp_pos.ne']
  ring

/-- **Canonical sign-partition opposite-class conditional variance (no zero-atom hypothesis):**
on `{(X > 0 ∧ X' ≤ 0) ∨ (X ≤ 0 ∧ X' > 0)}`, for **every** `StandardizedLaw P`,
`E[(X - X')^2 | opp-class] = (1 + 4 m^2 + β)/(2 p) + (1 + 4 m^2 - β)/(2 (1 - p))`. -/
theorem StandardizedLaw.partition_oppSign_cond_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    let Q := (P : Measure ℝ).prod (P : Measure ℝ)
    let E := (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioi (0 : ℝ))ᶜ) ∪
      ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ))
    let p := (P : Measure ℝ).real (Set.Ioi 0)
    0 < Q.real E ∧
      (∫ z in E, (z.1 - z.2) ^ 2 ∂Q) / Q.real E =
        oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p := by
  dsimp only
  set Q := (P : Measure ℝ).prod (P : Measure ℝ)
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := hP.real_positive_weight_mem_Ioo
  have hp_pos : 0 < p := hp_ioo.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
  have hq_eq : (P : Measure ℝ).real (Set.Ioi (0 : ℝ))ᶜ = 1 - p := by
    rw [measureReal_compl measurableSet_Ioi, probReal_univ]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioi (0 : ℝ))ᶜ)
      ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 => hx2.1 hx1.1
  have hm2 : MeasurableSet ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.compl.prod measurableSet_Ioi
  have hQ_mass : Q.real ((Set.Ioi (0 : ℝ) ×ˢ (Set.Ioi (0 : ℝ))ᶜ) ∪
      ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ))) = 2 * p * (1 - p) := by
    rw [measureReal_union hdisj hm2]
    dsimp [Q, Measure.real]
    rw [Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]
    change p * (P : Measure ℝ).real (Set.Ioi 0)ᶜ +
      (P : Measure ℝ).real (Set.Ioi 0)ᶜ * p = 2 * p * (1 - p)
    rw [hq_eq]; ring
  have hQ_pos : 0 < Q.real ((Set.Ioi (0 : ℝ) ×ˢ (Set.Ioi (0 : ℝ))ᶜ) ∪
      ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ))) := by
    rw [hQ_mass]; positivity
  refine ⟨hQ_pos, ?_⟩
  have hc1 : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) = -halfAbsMean P := by
    rw [setIntegral_compl_Ioi_eq_Iio_of_zero rfl]
    have h := hP.integral_neg_Iio_eq_halfAbsMean
    rw [integral_neg] at h; linarith
  have hc2 : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ^ 2 ∂(P : Measure ℝ)) = negSecondMoment P :=
    setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)
  rw [setIntegral_union hdisj hm2 hP.integrable_sub_sq_prod.integrableOn
    hP.integrable_sub_sq_prod.integrableOn,
    hP.integral_sub_sq_prod_rect (Set.Ioi 0) (Set.Ioi 0)ᶜ,
    hP.integral_sub_sq_prod_rect (Set.Ioi 0)ᶜ (Set.Ioi 0),
    hc1, hc2, hq_eq, hQ_mass]
  change (posSecondMoment P * (1 - p) - 2 * halfAbsMean P * (-halfAbsMean P) +
      p * negSecondMoment P +
      (negSecondMoment P * p - 2 * (-halfAbsMean P) * halfAbsMean P +
        (1 - p) * posSecondMoment P)) / (2 * p * (1 - p)) = _
  rw [posSecondMoment_eq hP, negSecondMoment_eq hP]
  unfold oppSignCondVarFormula
  field_simp [hp_pos.ne', hq_pos.ne']
  ring

/-- Convexity of `p ↦ oppSignCondVarFormula m β p` on `(0, 1)` whenever `|β| ≤ 1 + 4 m^2`
(in particular for every `|β| ≤ 1`, `sections/acquisition.tex`, line 380). -/
theorem convexOn_oppSignCondVarFormula {m beta : ℝ} (hb : |beta| ≤ 1 + 4 * m ^ 2) :
    ConvexOn ℝ (Set.Ioo 0 1) (oppSignCondVarFormula m beta) := by
  have hc1 : 0 ≤ (1 + 4 * m ^ 2 + beta) / 2 := by linarith [(abs_le.mp hb).1]
  have hc2 : 0 ≤ (1 + 4 * m ^ 2 - beta) / 2 := by linarith [(abs_le.mp hb).2]
  have hinv_conv : ∀ {x y u v : ℝ}, 0 < x → 0 < y → 0 ≤ u → 0 ≤ v → u + v = 1 →
      1 / (u * x + v * y) ≤ u / x + v / y := by
    intro x y u v hx hy hu hv huv
    have hxy : 0 < u * x + v * y := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [zero_mul, zero_add] at huv ⊢; rw [huv, one_mul]; exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv hy.le)
    rw [div_le_iff₀ hxy]
    have hid : (u / x + v / y) * (u * x + v * y) - 1 =
        (u ^ 2 + v ^ 2 - 1) + u * v * ((x ^ 2 + y ^ 2) / (x * y)) := by
      field_simp [hx.ne', hy.ne']; ring
    have huv2 : u ^ 2 + v ^ 2 - 1 = -2 * u * v := by nlinarith [huv]
    have hdiff : (u / x + v / y) * (u * x + v * y) - 1 =
        u * v * (x - y) ^ 2 / (x * y) := by
      rw [hid, huv2]
      field_simp [hx.ne', hy.ne']; ring
    have hnn : 0 ≤ u * v * (x - y) ^ 2 / (x * y) := by positivity
    linarith
  refine ⟨convex_Ioo 0 1, fun x hx y hy u v hu hv huv => ?_⟩
  simp only [smul_eq_mul, oppSignCondVarFormula]
  have h1 := hinv_conv hx.1 hy.1 hu hv huv
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have h2 := hinv_conv h1x h1y hu hv huv
  have h1c : 1 - (u * x + v * y) = u * (1 - x) + v * (1 - y) := by linear_combination -huv
  rw [h1c]
  have hm1 := mul_le_mul_of_nonneg_left h1 hc1
  have hm2 := mul_le_mul_of_nonneg_left h2 hc2
  have huxy : 0 < u * x + v * y := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢; rw [huv, one_mul]; exact hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx.1) (mul_nonneg hv hy.1.le)
  have huxy1 : 0 < u * (1 - x) + v * (1 - y) := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢; rw [huv, one_mul]; exact h1y
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' h1x) (mul_nonneg hv h1y.le)
  have hlhs : ((1 + 4 * m ^ 2 + beta) / 2) * (1 / (u * x + v * y)) +
      ((1 + 4 * m ^ 2 - beta) / 2) * (1 / (u * (1 - x) + v * (1 - y))) =
      (1 + 4 * m ^ 2 + beta) / (2 * (u * x + v * y)) +
        (1 + 4 * m ^ 2 - beta) / (2 * (u * (1 - x) + v * (1 - y))) := by
    field_simp [huxy.ne', huxy1.ne']
  have hrhs : ((1 + 4 * m ^ 2 + beta) / 2) * (u / x + v / y) +
      ((1 + 4 * m ^ 2 - beta) / 2) * (u / (1 - x) + v / (1 - y)) =
      u * ((1 + 4 * m ^ 2 + beta) / (2 * x) + (1 + 4 * m ^ 2 - beta) / (2 * (1 - x))) +
        v * ((1 + 4 * m ^ 2 + beta) / (2 * y) + (1 + 4 * m ^ 2 - beta) / (2 * (1 - y))) := by
    field_simp [hx.1.ne', hy.1.ne', h1x.ne', h1y.ne']
    ring
  linarith

/-- Affinity of `β ↦ oppSignCondVarFormula m β p` (`sections/acquisition.tex`, line 380). -/
theorem oppSignCondVarFormula_affine_beta (m b₁ b₂ p u v : ℝ) (huv : u + v = 1) :
    oppSignCondVarFormula m (u * b₁ + v * b₂) p =
      u * oppSignCondVarFormula m b₁ p + v * oppSignCondVarFormula m b₂ p := by
  unfold oppSignCondVarFormula
  have h1 : (1 : ℝ) + 4 * m ^ 2 = (u + v) * (1 + 4 * m ^ 2) := by rw [huv, one_mul]
  calc ((1 + 4 * m ^ 2) + (u * b₁ + v * b₂)) / (2 * p) +
        ((1 + 4 * m ^ 2) - (u * b₁ + v * b₂)) / (2 * (1 - p))
      = ((u + v) * (1 + 4 * m ^ 2) + (u * b₁ + v * b₂)) / (2 * p) +
          ((u + v) * (1 + 4 * m ^ 2) - (u * b₁ + v * b₂)) / (2 * (1 - p)) := by rw [← h1]
    _ = u * ((1 + 4 * m ^ 2 + b₁) / (2 * p) + (1 + 4 * m ^ 2 - b₁) / (2 * (1 - p))) +
          v * ((1 + 4 * m ^ 2 + b₂) / (2 * p) + (1 + 4 * m ^ 2 - b₂) / (2 * (1 - p))) := by
          ring

/-! ## Central-gap defect decomposition and quadratic barriers (`j:local:moments`(b)) -/

/-- Positive-side inward second-moment excess `R_+ = E[X_+^2] - m B` (`sections/core.tex`, line 202). -/
def centralRPos (P : ProbabilityMeasure ℝ) (B : ℝ) : ℝ :=
  posSecondMoment P - halfAbsMean P * B

/-- Negative-side inward second-moment excess `R_- = E[X_-^2] - m A` (`sections/core.tex`, line 202). -/
def centralRNeg (P : ProbabilityMeasure ℝ) (A : ℝ) : ℝ :=
  negSecondMoment P - halfAbsMean P * A

/-- Positive-side inward third-moment excess `T_+ = E[X_+^3] - m B^2` (`sections/core.tex`, line 201). -/
def centralTPos (P : ProbabilityMeasure ℝ) (B : ℝ) : ℝ :=
  posThirdMoment P - halfAbsMean P * B ^ 2

/-- Negative-side inward third-moment excess `T_- = E[X_-^3] - m A^2` (`sections/core.tex`, line 201). -/
def centralTNeg (P : ProbabilityMeasure ℝ) (A : ℝ) : ℝ :=
  negThirdMoment P - halfAbsMean P * A ^ 2

/-- **Central-gap moment bounds (`Theorem j:core:defect`, lines 200–221; `j:local:moments`(b), lines 384–385):**
when `(-A, B)` (`0 ≤ A`, `0 ≤ B`) is a central support gap (`∀ᵐ x ∂P, x ≤ -A ∨ B ≤ x`),
`R_± ≥ 0`, `T_± ≥ 0`, `2 B R_+ ≤ T_+`, `2 A R_- ≤ T_-`, `A ≤ a_- / m`, `B ≤ a_+ / m`, and `A * B ≤ 1`. -/
theorem StandardizedLaw.central_gap_moment_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x) :
    0 ≤ centralRPos P B ∧
      0 ≤ centralRNeg P A ∧
      0 ≤ centralTPos P B ∧
      0 ≤ centralTNeg P A ∧
      2 * B * centralRPos P B ≤ centralTPos P B ∧
      2 * A * centralRNeg P A ≤ centralTNeg P A ∧
      A ≤ negSecondMoment P / halfAbsMean P ∧
      B ≤ posSecondMoment P / halfAbsMean P ∧
      A * B ≤ 1 := by
  have hpos_ae : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)), 0 < x ∧ B ≤ x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hgap] with x hx hpos
    have hx0 : 0 < x := Set.mem_Ioi.mp hpos
    rcases hx with hxA | hxB
    · linarith
    · exact ⟨hx0, hxB⟩
  have hneg_ae : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Iio 0)), x < 0 ∧ A ≤ -x := by
    rw [ae_restrict_iff' measurableSet_Iio]
    filter_upwards [hgap] with x hx hneg
    have hx0 : x < 0 := Set.mem_Iio.mp hneg
    rcases hx with hxA | hxB
    · exact ⟨hx0, by linarith⟩
    · linarith
  have hRp : 0 ≤ centralRPos P B := by
    have heq : (∫ x in Set.Ioi (0 : ℝ), (1 * x ^ 2 + (-B) * x) ∂(P : Measure ℝ)) =
        centralRPos P B := by
      rw [integral_lin2 hP.integrable_sq.restrict hP.integrable_id.restrict]
      unfold centralRPos posSecondMoment halfAbsMean
      ring
    rw [← heq]
    refine integral_nonneg_of_ae (hpos_ae.mono fun x ⟨hx0, hxB⟩ => ?_)
    show (0 : ℝ) ≤ 1 * x ^ 2 + (-B) * x
    nlinarith
  have hRn : 0 ≤ centralRNeg P A := by
    have heq : (∫ x in Set.Iio (0 : ℝ), (1 * x ^ 2 + A * x) ∂(P : Measure ℝ)) =
        centralRNeg P A := by
      rw [integral_lin2 hP.integrable_sq.restrict hP.integrable_id.restrict]
      unfold centralRNeg negSecondMoment
      rw [← hP.integral_neg_Iio_eq_halfAbsMean, integral_neg]
      ring
    rw [← heq]
    refine integral_nonneg_of_ae (hneg_ae.mono fun x ⟨hx0, hxA⟩ => ?_)
    show (0 : ℝ) ≤ 1 * x ^ 2 + A * x
    nlinarith
  have hTp_diff : 0 ≤ centralTPos P B - 2 * B * centralRPos P B := by
    have heq : (∫ x in Set.Ioi (0 : ℝ),
        (1 * |x| ^ 3 + (-2 * B) * x ^ 2 + B ^ 2 * x) ∂(P : Measure ℝ)) =
        centralTPos P B - 2 * B * centralRPos P B := by
      rw [integral_lin3 hP.integrable_abs_cube.restrict hP.integrable_sq.restrict
        hP.integrable_id.restrict]
      unfold centralTPos centralRPos posThirdMoment posSecondMoment halfAbsMean
      ring
    rw [← heq]
    refine integral_nonneg_of_ae (hpos_ae.mono fun x ⟨hx0, _⟩ => ?_)
    show (0 : ℝ) ≤ 1 * |x| ^ 3 + (-2 * B) * x ^ 2 + B ^ 2 * x
    rw [abs_of_pos hx0]
    have hid : 1 * x ^ 3 + (-2 * B) * x ^ 2 + B ^ 2 * x = x * (x - B) ^ 2 := by ring
    rw [hid]
    exact mul_nonneg hx0.le (sq_nonneg _)
  have hTn_diff : 0 ≤ centralTNeg P A - 2 * A * centralRNeg P A := by
    have heq : (∫ x in Set.Iio (0 : ℝ),
        (1 * |x| ^ 3 + (-2 * A) * x ^ 2 + (-A ^ 2) * x) ∂(P : Measure ℝ)) =
        centralTNeg P A - 2 * A * centralRNeg P A := by
      rw [integral_lin3 hP.integrable_abs_cube.restrict hP.integrable_sq.restrict
        hP.integrable_id.restrict]
      unfold centralTNeg centralRNeg negThirdMoment negSecondMoment
      rw [← hP.integral_neg_Iio_eq_halfAbsMean, integral_neg]
      ring
    rw [← heq]
    refine integral_nonneg_of_ae (hneg_ae.mono fun x ⟨hx0, _⟩ => ?_)
    show (0 : ℝ) ≤ 1 * |x| ^ 3 + (-2 * A) * x ^ 2 + (-A ^ 2) * x
    rw [abs_of_neg hx0]
    have hid : 1 * (-x) ^ 3 + (-2 * A) * x ^ 2 + (-A ^ 2) * x = (-x) * ((-x) - A) ^ 2 := by ring
    rw [hid]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hTp : 0 ≤ centralTPos P B := by nlinarith
  have hTn : 0 ≤ centralTNeg P A := by nlinarith
  have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hA_le : A ≤ negSecondMoment P / halfAbsMean P := by
    rw [le_div_iff₀ hm_pos]
    unfold centralRNeg at hRn
    linarith
  have hB_le : B ≤ posSecondMoment P / halfAbsMean P := by
    rw [le_div_iff₀ hm_pos]
    unfold centralRPos at hRp
    linarith
  have hAB : A * B ≤ 1 := by
    have hnn : 0 ≤ ∫ x : ℝ, (1 * x ^ 2 + (A - B) * x + (-(A * B)) * (1 : ℝ)) ∂(P : Measure ℝ) := by
      refine integral_nonneg_of_ae (hgap.mono fun x hx => ?_)
      show (0 : ℝ) ≤ 1 * x ^ 2 + (A - B) * x + (-(A * B)) * 1
      have hid : 1 * x ^ 2 + (A - B) * x + (-(A * B)) * 1 = (x + A) * (x - B) := by ring
      rw [hid]
      rcases hx with hxA | hxB
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    rw [integral_lin3 hP.integrable_sq hP.integrable_id (integrable_const 1),
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      hP.second_moment_one, hP.mean_zero] at hnn
    linarith
  exact ⟨hRp, hRn, hTp, hTn, by linarith, by linarith, hA_le, hB_le, hAB⟩

/-- **Exact defect decomposition (`j:core:gap-defect`, `sections/core.tex`, line 207;
`sections/acquisition.tex`, line 383):**
for any standardized law `P`, gap parameters `A, B`, and outer gap integral `J_o`,
with `J = m (A + B)^2 + J_o` and `σ = √10`,
`D = (3 + σ) ρ - γ - 3 J = m (√(σ + 1) A - √(σ - 1) B)^2 + (σ - 1) T_+ + (σ + 1) T_- + 3 (T_+ + T_- - J_o)`. -/
theorem StandardizedLaw.central_gap_defect_decomposition {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (A B J_o : ℝ) :
    let σ := Real.sqrt 10
    let m := halfAbsMean P
    let J := m * (A + B) ^ 2 + J_o
    let D := (3 + σ) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * J
    D = m * (Real.sqrt (σ + 1) * A - Real.sqrt (σ - 1) * B) ^ 2 +
      (σ - 1) * centralTPos P B + (σ + 1) * centralTNeg P A +
      3 * (centralTPos P B + centralTNeg P A - J_o) := by
  dsimp only
  set σ := Real.sqrt 10
  have hσ2 : σ ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ_gt : 3 < σ := by
    rw [← hsqrt9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsp1 : (Real.sqrt (σ + 1)) ^ 2 = σ + 1 := Real.sq_sqrt (by linarith)
  have hsm1 : (Real.sqrt (σ - 1)) ^ 2 = σ - 1 := Real.sq_sqrt (by linarith)
  have hprod : Real.sqrt (σ + 1) * Real.sqrt (σ - 1) = 3 := by
    rw [← Real.sqrt_mul (by linarith)]
    have h9 : (σ + 1) * (σ - 1) = 9 := by nlinarith [hσ2]
    rw [h9, hsqrt9]
  have hsq : (Real.sqrt (σ + 1) * A - Real.sqrt (σ - 1) * B) ^ 2 =
      (σ + 1) * A ^ 2 - 6 * A * B + (σ - 1) * B ^ 2 := by
    calc (Real.sqrt (σ + 1) * A - Real.sqrt (σ - 1) * B) ^ 2
        = (Real.sqrt (σ + 1)) ^ 2 * A ^ 2 -
            2 * (Real.sqrt (σ + 1) * Real.sqrt (σ - 1)) * A * B +
            (Real.sqrt (σ - 1)) ^ 2 * B ^ 2 := by ring
      _ = (σ + 1) * A ^ 2 - 6 * A * B + (σ - 1) * B ^ 2 := by
            rw [hsp1, hsm1, hprod]; ring
  rw [hsq]
  unfold centralTPos centralTNeg
  rw [posThirdMoment_eq hP, negThirdMoment_eq hP]
  ring

/-- **Central-gap quadratic barriers and lower bounds (`j:local:moments`(b), lines 385–388):**
under `∀ᵐ x ∂P, x ≤ -A ∨ B ≤ x` (`0 < A`, `0 < B`) and outer-gap bound
`J_o ≤ (T_+ - 2 B R_+) + (T_- - 2 A R_-)`,
`D` satisfies `(A + B)^2 ≥ (ρ - D / (σ - 1)) / m`, the quadratic barriers for `B` and `A`,
and the explicit positive-root lower bounds whenever `D < (σ - 1) b_+` or `D < (σ + 1) b_-`. -/
theorem StandardizedLaw.central_gap_quadratic_barriers {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {A B J_o : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x)
    (hJo : J_o ≤ (centralTPos P B - 2 * B * centralRPos P B) +
      (centralTNeg P A - 2 * A * centralRNeg P A)) :
    let σ := Real.sqrt 10
    let m := halfAbsMean P
    let D := (3 + σ) * thirdAbsoluteMoment P - thirdSignedMoment P -
      3 * (m * (A + B) ^ 2 + J_o)
    (thirdAbsoluteMoment P - D / (σ - 1)) / m ≤ (A + B) ^ 2 ∧
      (σ - 1) * posThirdMoment P + 6 * posSecondMoment P * B - (σ + 5) * m * B ^ 2 ≤ D ∧
      (σ + 1) * negThirdMoment P + 6 * negSecondMoment P * A - (σ + 7) * m * A ^ 2 ≤ D ∧
      (D < (σ - 1) * posThirdMoment P →
        (3 * posSecondMoment P +
          Real.sqrt (9 * posSecondMoment P ^ 2 +
            (σ + 5) * m * ((σ - 1) * posThirdMoment P - D))) / ((σ + 5) * m) ≤ B) ∧
      (D < (σ + 1) * negThirdMoment P →
        (3 * negSecondMoment P +
          Real.sqrt (9 * negSecondMoment P ^ 2 +
            (σ + 7) * m * ((σ + 1) * negThirdMoment P - D))) / ((σ + 7) * m) ≤ A) := by
  obtain ⟨hRp, hRn, hTp, hTn, _, _, _, _, _⟩ := hP.central_gap_moment_bounds hA.le hB.le hgap
  have hdec := hP.central_gap_defect_decomposition A B J_o
  dsimp only at hdec ⊢
  set σ := Real.sqrt 10
  set m := halfAbsMean P
  set D := (3 + σ) * thirdAbsoluteMoment P - thirdSignedMoment P -
    3 * (m * (A + B) ^ 2 + J_o)
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ_gt : 3 < σ := by
    rw [← hsqrt9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hσm1 : 0 < σ - 1 := by linarith
  have houter : 2 * B * centralRPos P B + 2 * A * centralRNeg P A ≤
      centralTPos P B + centralTNeg P A - J_o := by linarith
  have hsq_nn : 0 ≤ m * (Real.sqrt (σ + 1) * A - Real.sqrt (σ - 1) * B) ^ 2 :=
    mul_nonneg hm_pos.le (sq_nonneg _)
  have hTsum_le : centralTPos P B + centralTNeg P A ≤ D / (σ - 1) := by
    rw [le_div_iff₀ hσm1]
    have hnn3 : 0 ≤ 3 * (centralTPos P B + centralTNeg P A - J_o) := by nlinarith
    have hsp_ge : (σ - 1) * centralTNeg P A ≤ (σ + 1) * centralTNeg P A := by nlinarith
    linarith [hdec]
  have hAB_sq : (thirdAbsoluteMoment P - D / (σ - 1)) / m ≤ (A + B) ^ 2 := by
    rw [div_le_iff₀ hm_pos]
    have hTsum_eq : centralTPos P B + centralTNeg P A =
        thirdAbsoluteMoment P - m * (A ^ 2 + B ^ 2) := by
      unfold centralTPos centralTNeg
      linarith [posThirdMoment_add_negThirdMoment hP]
    have hAB_ge : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
    have hmAB : m * (A ^ 2 + B ^ 2) ≤ m * (A + B) ^ 2 :=
      mul_le_mul_of_nonneg_left hAB_ge hm_pos.le
    linarith
  have hbarB : (σ - 1) * posThirdMoment P + 6 * posSecondMoment P * B -
      (σ + 5) * m * B ^ 2 ≤ D := by
    have h1 : (σ - 1) * centralTPos P B + 6 * B * centralRPos P B ≤ D := by
      have htn_nn : 0 ≤ (σ + 1) * centralTNeg P A := by positivity
      have hrn_nn : 0 ≤ 6 * A * centralRNeg P A := by positivity
      linarith [hdec, houter]
    have hid : (σ - 1) * centralTPos P B + 6 * B * centralRPos P B =
        (σ - 1) * posThirdMoment P + 6 * posSecondMoment P * B - (σ + 5) * m * B ^ 2 := by
      unfold centralTPos centralRPos; ring
    linarith
  have hbarA : (σ + 1) * negThirdMoment P + 6 * negSecondMoment P * A -
      (σ + 7) * m * A ^ 2 ≤ D := by
    have h1 : (σ + 1) * centralTNeg P A + 6 * A * centralRNeg P A ≤ D := by
      have htp_nn : 0 ≤ (σ - 1) * centralTPos P B := by positivity
      have hrp_nn : 0 ≤ 6 * B * centralRPos P B := by positivity
      linarith [hdec, houter]
    have hid : (σ + 1) * centralTNeg P A + 6 * A * centralRNeg P A =
        (σ + 1) * negThirdMoment P + 6 * negSecondMoment P * A - (σ + 7) * m * A ^ 2 := by
      unfold centralTNeg centralRNeg; ring
    linarith
  have hroot : ∀ {α β c x : ℝ}, 0 < α → 0 < β → 0 < c → 0 < x →
      c ≤ α * x ^ 2 - 2 * β * x → (β + Real.sqrt (β ^ 2 + α * c)) / α ≤ x := by
    intro α β c x hα hβ hc hx hq
    rw [div_le_iff₀ hα]
    have hsq : β ^ 2 + α * c ≤ (α * x - β) ^ 2 := by nlinarith
    have hax_pos : 0 < α * x - β := by
      by_contra hle
      have hneg : α * x ^ 2 - 2 * β * x < 0 := by nlinarith [not_lt.mp hle]
      linarith
    have hle_sqrt : Real.sqrt (β ^ 2 + α * c) ≤ α * x - β := by
      rw [← Real.sqrt_sq hax_pos.le]
      exact Real.sqrt_le_sqrt hsq
    linarith
  refine ⟨hAB_sq, hbarB, hbarA, ?_, ?_⟩
  · intro hDlt
    have hα : 0 < (σ + 5) * m := by positivity
    have hβ : 0 < 3 * posSecondMoment P := by
      linarith [hP.pos_and_neg_secondMoment_pos.1]
    have hc : 0 < (σ - 1) * posThirdMoment P - D := sub_pos.mpr hDlt
    have hq : (σ - 1) * posThirdMoment P - D ≤
        ((σ + 5) * m) * B ^ 2 - 2 * (3 * posSecondMoment P) * B := by linarith [hbarB]
    have hr := hroot hα hβ hc hB hq
    have hrew : (3 * posSecondMoment P) ^ 2 = 9 * posSecondMoment P ^ 2 := by ring
    rwa [hrew] at hr
  · intro hDlt
    have hα : 0 < (σ + 7) * m := by positivity
    have hβ : 0 < 3 * negSecondMoment P := by
      linarith [hP.pos_and_neg_secondMoment_pos.2]
    have hc : 0 < (σ + 1) * negThirdMoment P - D := sub_pos.mpr hDlt
    have hq : (σ + 1) * negThirdMoment P - D ≤
        ((σ + 7) * m) * A ^ 2 - 2 * (3 * negSecondMoment P) * A := by linarith [hbarA]
    have hr := hroot hα hβ hc hA hq
    have hrew : (3 * negSecondMoment P) ^ 2 = 9 * negSecondMoment P ^ 2 := by ring
    rwa [hrew] at hr

end BerryEsseen
