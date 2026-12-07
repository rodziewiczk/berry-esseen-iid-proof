module

public import BerryEsseen.Probability.ConditionalThirdMoments
public import BerryEsseen.Probability.Reflection
public import BerryEsseen.Analysis.ConditionalPricing
public import BerryEsseen.Certificates.SignMassAndKExactCerts
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sign-mass lower bounds and scalar consequences of the inward budget (`j:local:sign-mass`)

This file formalizes Lemma `j:local:sign-mass` (`sections/acquisition.tex`, labels
`j:local:ext:sign-mass`, `j:local:sign-mass`, `j:local:ext:inward-scalar`,
`j:local:ext:inward-I`, `j:local:ext:inward-deficit`, `j:local:ext:inward-quadratic`)
on actual Borel probability measures `P : ProbabilityMeasure ℝ` satisfying
`StandardizedLaw P`, using the certificates `C67`–`C71` from
`BerryEsseen/Certificates/SignMassAndKExactCerts.lean`:

1. **Lemma `j:local:sign-mass`(i) (`C67`, `C68`):**
   Without assuming bounded support, a central gap, or absence of a zero atom,
   both strict sign events satisfy
   `ρ^2 * P(X > 0) ≥ 8 (7 √7 - 17) / 27 > 11261 / 25000` and
   `ρ^2 * P(X < 0) ≥ 8 (7 √7 - 17) / 27 > 11261 / 25000`.
   The proof combines three division-free quadratic restriction integrals on `{x > 0}`
   and `{x ≤ 0}` with an exact sum-of-squares algebraic certificate for
   `(a^2 + (1 - a)^2)^2 / a ≥ 8 (7 √7 - 17) / 27` (`a > 0`, attained at `(1 + √7)/6`),
   and transfers to `{x < 0}` via `StandardizedLaw.reflected` without losing zero atoms.

2. **Lemma `j:local:sign-mass`(ii) (`C69`, `C70`, `C71`):**
   Under `p = P(X > 0) ≤ 1/2` and inward support bounds `U_0 ≤ a_0`, `-a_1 ≤ U_1` a.e.
   with `a_0 + a_1 ≤ d` (`0 < d`), single-parameter Hankel integration with
   `k = s / ((1 - p) d)` proves `ρ ≥ I(p, s, d)` (`j:local:ext:inward-I`) with zero
   division by `a_0` or `a_1` (handling degenerate zero-variance components seamlessly).
   From `C69`–`C71` we then establish the exact `s`-derivative of `I(p, s, d)` and all
   three scalar consequences on `p ∈ [l, u] ⊆ (0, 1/2]`, `0 < d ≤ l`, `s ≤ S`:
   - *Nonnegative derivative (`f ≥ 0`):* `ρ ≥ I(p, s, d) ≥ ρ_B(p) ≥ ρ_B(u)` and
     `∂_s I(p, s, d) ≥ l (1 - l) f / (u (1 - u) + S)^{5/2}`.
   - *Possible initial decrease (`j:local:ext:inward-deficit`):*
     `ρ ≥ I(p, s, d) ≥ ρ_B(u) - (-f)_+^2 / (2 B √(l (1 - l)))` with `B = 2 l / d - 3 u / 2 ≥ 5/4`.
   - *Quadratic contraction (`j:local:ext:inward-quadratic`):* under `ρ ≤ R`,
     `G s^2 + f s ≤ max(0, R - ρ_B(u)) * (u (1 - u) + S)^{3/2}` with
     `G ≥ 5 / (8 l (1 - l)) + 3/4 > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen

/-! ## Part (i): Algebraic minimization and universal sign-mass bounds (`C67`, `C68`) -/

/-- Exact sum-of-squares certificate showing that for every real `a`,
`27 * (a^2 + (1 - a)^2)^2 - 8 * (7 * √7 - 17) * a` has a double root at
`a_* = (1 + √7) / 6` and a strictly positive quadratic cofactor. -/
theorem signMass_sos_identity (a : ℝ) :
    let s := Real.sqrt 7
    12 * (27 * (a ^ 2 + (1 - a) ^ 2) ^ 2 - 8 * (7 * s - 17) * a) =
      (6 * a - 1 - s) ^ 2 * ((6 * a + s - 5) ^ 2 + 8 * (5 - s)) := by
  dsimp only
  set s := Real.sqrt 7
  have hs2 : s ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs3 : s ^ 3 = 7 * s := by
    calc s ^ 3 = s ^ 2 * s := by ring
      _ = 7 * s := by rw [hs2]
  have hs4 : s ^ 4 = 49 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = 49 := by rw [hs2]; norm_num
  ring_nf
  rw [hs4, hs3, hs2]
  ring

/-- Global minimum of `signMassProfile a = (a^2 + (1 - a)^2)^2 / a` on `(0, ∞)` (`C67`). -/
theorem signMassProfile_ge_signMassConst {a : ℝ} (ha : 0 < a) :
    signMassConst ≤ signMassProfile a := by
  unfold signMassConst signMassProfile
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 27) ha]
  have hsos := signMass_sos_identity a
  dsimp only at hsos
  have h5s : 0 < 5 - Real.sqrt 7 := by linarith [sqrt7_bounds.2]
  have hrhs : 0 ≤ (6 * a - 1 - Real.sqrt 7) ^ 2 *
      ((6 * a + Real.sqrt 7 - 5) ^ 2 + 8 * (5 - Real.sqrt 7)) := by
    positivity
  linarith

/-- Attainment of `signMassConst` at `a_* = (1 + √7) / 6 ∈ (0, 1)`. -/
theorem signMassProfile_eq_at_minimizer :
    signMassProfile ((1 + Real.sqrt 7) / 6) = signMassConst := by
  set a : ℝ := (1 + Real.sqrt 7) / 6
  have ha : 0 < a := by
    dsimp [a]
    linarith [sqrt7_bounds.1]
  unfold signMassProfile signMassConst
  rw [div_eq_div_iff ha.ne' (by norm_num : (27 : ℝ) ≠ 0)]
  have hsos := signMass_sos_identity a
  dsimp only at hsos
  have hroot : 6 * a - 1 - Real.sqrt 7 = 0 := by dsimp [a]; ring
  rw [hroot] at hsos
  norm_num at hsos
  linarith

/-- **Lemma `j:local:sign-mass`(i), positive tail (`C67`):**
for every standardized Borel probability law `P` (with no bounded-support, central-gap,
or zero-atom-exclusion hypothesis),
`8 * (7 * √7 - 17) / 27 ≤ (E|X|^3)^2 * P(X > 0)`. -/
theorem StandardizedLaw.signMassConst_le_rho_sq_mul_pos_prob {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    signMassConst ≤ (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Set.Ioi 0) := by
  set p : ℝ := (P : Measure ℝ).real (Set.Ioi 0)
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := hP.real_positive_weight_mem_Ioo
  have hp_pos : 0 < p := hp_ioo.1
  set m : ℝ := ∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ)
  set a : ℝ := ∫ x in Set.Ioi (0 : ℝ), x ^ 2 ∂(P : Measure ℝ)
  set b_pos : ℝ := ∫ x in Set.Ioi (0 : ℝ), |x| ^ 3 ∂(P : Measure ℝ)
  set b_neg : ℝ := ∫ x in (Set.Ioi (0 : ℝ))ᶜ, |x| ^ 3 ∂(P : Measure ℝ)
  have hm_pos : 0 < m := by
    dsimp [m]
    rw [setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x),
      probMeasure_coe_eq_measureReal P (Set.Ioi 0)]
    exact mul_pos hp_pos hP.positive_component_mean_pos
  have hp_restrict : ((P : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).real Set.univ = p := by
    dsimp [p]
    rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
  have hm_sq_le : m ^ 2 ≤ p * a := by
    have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), (p * x - m) ^ 2 ∂(P : Measure ℝ) :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x : ℝ => (p * x - m) ^ 2) =
        fun x : ℝ => (p ^ 2 * x ^ 2 - (2 * p * m) * x) + m ^ 2 := by
      funext x; ring
    have hi1 : Integrable (fun x : ℝ => p ^ 2 * x ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := hP.integrable_sq.restrict.const_mul (p ^ 2)
    have hi2 : Integrable (fun x : ℝ => (2 * p * m) * x)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := hP.integrable_id.restrict.const_mul (2 * p * m)
    have hi12 : Integrable (fun x : ℝ => p ^ 2 * x ^ 2 - (2 * p * m) * x)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := hi1.sub hi2
    rw [hexp, integral_add hi12 (integrable_const (m ^ 2)),
      integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
      integral_const, hp_restrict, smul_eq_mul] at hnn
    change 0 ≤ p ^ 2 * a - 2 * p * m * m + p * m ^ 2 at hnn
    have hfac : p ^ 2 * a - 2 * p * m * m + p * m ^ 2 = p * (p * a - m ^ 2) := by ring
    rw [hfac] at hnn
    have hsub : 0 ≤ p * a - m ^ 2 := nonneg_of_mul_nonneg_right hnn hp_pos
    linarith
  have ha_pos : 0 < a := by
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
    exact pos_of_mul_pos_right (lt_of_lt_of_le hm2_pos hm_sq_le) hp_pos.le
  have hm_abs_pos : (∫ x in Set.Ioi (0 : ℝ), |x| ∂(P : Measure ℝ)) = m := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    exact abs_of_pos (Set.mem_Ioi.mp hx)
  have hm_abs_neg : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, |x| ∂(P : Measure ℝ)) = m := by
    have hcongr : Set.EqOn (fun x : ℝ => |x|) (fun x : ℝ => -x) (Set.Ioi 0)ᶜ := by
      intro x hx
      exact abs_of_nonpos (not_lt.mp hx)
    rw [setIntegral_congr_fun measurableSet_Ioi.compl hcongr, integral_neg]
    have hsum := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_id
    rw [hP.mean_zero] at hsum
    change m + ∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ) = 0 at hsum
    linarith
  have ha_neg : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ^ 2 ∂(P : Measure ℝ)) = 1 - a := by
    have hsum := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_sq
    rw [hP.second_moment_one] at hsum
    change a + ∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ^ 2 ∂(P : Measure ℝ) = 1 at hsum
    linarith
  have hb_sum : b_pos + b_neg = thirdAbsoluteMoment P :=
    integral_add_compl measurableSet_Ioi hP.integrable_abs_cube
  have ha_sq_le : a ^ 2 ≤ m * b_pos := by
    have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), |x| * (m * |x| - a) ^ 2 ∂(P : Measure ℝ) :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg x) (sq_nonneg _)
    have hexp : (fun x : ℝ => |x| * (m * |x| - a) ^ 2) =
        fun x : ℝ => (m ^ 2 * |x| ^ 3 - (2 * m * a) * x ^ 2) + a ^ 2 * |x| := by
      funext x
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      calc |x| * (m * |x| - a) ^ 2
          = m ^ 2 * |x| ^ 3 - 2 * m * a * |x| ^ 2 + a ^ 2 * |x| := by ring
        _ = (m ^ 2 * |x| ^ 3 - (2 * m * a) * x ^ 2) + a ^ 2 * |x| := by rw [hsq]
    have hi1 : Integrable (fun x : ℝ => m ^ 2 * |x| ^ 3)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := hP.integrable_abs_cube.restrict.const_mul (m ^ 2)
    have hi2 : Integrable (fun x : ℝ => (2 * m * a) * x ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := hP.integrable_sq.restrict.const_mul (2 * m * a)
    have hi12 : Integrable (fun x : ℝ => m ^ 2 * |x| ^ 3 - (2 * m * a) * x ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := hi1.sub hi2
    have hi3 : Integrable (fun x : ℝ => a ^ 2 * |x|)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
      have habs : Integrable (fun x : ℝ => |x|) (P : Measure ℝ) := by
        simpa only [Real.norm_eq_abs] using hP.integrable_id.norm
      exact habs.restrict.const_mul (a ^ 2)
    rw [hexp, integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hm_abs_pos] at hnn
    change 0 ≤ m ^ 2 * b_pos - 2 * m * a * a + a ^ 2 * m at hnn
    have hfac : m ^ 2 * b_pos - 2 * m * a * a + a ^ 2 * m = m * (m * b_pos - a ^ 2) := by ring
    rw [hfac] at hnn
    have hsub : 0 ≤ m * b_pos - a ^ 2 := nonneg_of_mul_nonneg_right hnn hm_pos
    linarith
  have h1ma_sq_le : (1 - a) ^ 2 ≤ m * b_neg := by
    have hnn : 0 ≤ ∫ x in (Set.Ioi (0 : ℝ))ᶜ, |x| * (m * |x| - (1 - a)) ^ 2 ∂(P : Measure ℝ) :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg x) (sq_nonneg _)
    have hexp : (fun x : ℝ => |x| * (m * |x| - (1 - a)) ^ 2) =
        fun x : ℝ => (m ^ 2 * |x| ^ 3 - (2 * m * (1 - a)) * x ^ 2) + (1 - a) ^ 2 * |x| := by
      funext x
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      calc |x| * (m * |x| - (1 - a)) ^ 2
          = m ^ 2 * |x| ^ 3 - 2 * m * (1 - a) * |x| ^ 2 + (1 - a) ^ 2 * |x| := by ring
        _ = (m ^ 2 * |x| ^ 3 - (2 * m * (1 - a)) * x ^ 2) + (1 - a) ^ 2 * |x| := by
            rw [hsq]
    have hi1 : Integrable (fun x : ℝ => m ^ 2 * |x| ^ 3)
        ((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ) :=
      hP.integrable_abs_cube.restrict.const_mul (m ^ 2)
    have hi2 : Integrable (fun x : ℝ => (2 * m * (1 - a)) * x ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ) :=
      hP.integrable_sq.restrict.const_mul (2 * m * (1 - a))
    have hi12 : Integrable (fun x : ℝ => m ^ 2 * |x| ^ 3 - (2 * m * (1 - a)) * x ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ) := hi1.sub hi2
    have hi3 : Integrable (fun x : ℝ => (1 - a) ^ 2 * |x|)
        ((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ) := by
      have habs : Integrable (fun x : ℝ => |x|) (P : Measure ℝ) := by
        simpa only [Real.norm_eq_abs] using hP.integrable_id.norm
      exact habs.restrict.const_mul ((1 - a) ^ 2)
    rw [hexp, integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      ha_neg, hm_abs_neg] at hnn
    change 0 ≤ m ^ 2 * b_neg - 2 * m * (1 - a) * (1 - a) + (1 - a) ^ 2 * m at hnn
    have hfac : m ^ 2 * b_neg - 2 * m * (1 - a) * (1 - a) + (1 - a) ^ 2 * m =
        m * (m * b_neg - (1 - a) ^ 2) := by ring
    rw [hfac] at hnn
    have hsub : 0 ≤ m * b_neg - (1 - a) ^ 2 := nonneg_of_mul_nonneg_right hnn hm_pos
    linarith
  have hsum_le : a ^ 2 + (1 - a) ^ 2 ≤ m * thirdAbsoluteMoment P := by
    rw [← hb_sum]
    linarith
  have hsq_le : (a ^ 2 + (1 - a) ^ 2) ^ 2 ≤ a * ((thirdAbsoluteMoment P) ^ 2 * p) := by
    have hnn_lhs : 0 ≤ a ^ 2 + (1 - a) ^ 2 := by positivity
    have h1 : (a ^ 2 + (1 - a) ^ 2) ^ 2 ≤ (m * thirdAbsoluteMoment P) ^ 2 :=
      pow_le_pow_left₀ hnn_lhs hsum_le 2
    have h2 : (m * thirdAbsoluteMoment P) ^ 2 = m ^ 2 * (thirdAbsoluteMoment P) ^ 2 := by ring
    have h3 : m ^ 2 * (thirdAbsoluteMoment P) ^ 2 ≤ (p * a) * (thirdAbsoluteMoment P) ^ 2 :=
      mul_le_mul_of_nonneg_right hm_sq_le (sq_nonneg _)
    linarith
  have hprof_le : signMassProfile a ≤ (thirdAbsoluteMoment P) ^ 2 * p := by
    unfold signMassProfile
    rw [div_le_iff₀ ha_pos]
    linarith
  exact le_trans (signMassProfile_ge_signMassConst ha_pos) hprof_le

/-- Strict rational lower bound `11261 / 25000 < ρ^2 * P(X > 0)` (`C67`, `C68`). -/
theorem StandardizedLaw.pos_prob_mul_rho_sq_gt_rational {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (11261 / 25000 : ℝ) < (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Set.Ioi 0) :=
  lt_of_lt_of_le certConstSignMass_lower hP.signMassConst_le_rho_sq_mul_pos_prob

/-- **Lemma `j:local:sign-mass`(i), negative tail (`C67`):**
for every standardized Borel probability law `P` (retaining strict `Set.Iio 0` even when
`P({0}) > 0`), `8 * (7 * √7 - 17) / 27 ≤ (E|X|^3)^2 * P(X < 0)`. -/
theorem StandardizedLaw.signMassConst_le_rho_sq_mul_neg_prob {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    signMassConst ≤ (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Set.Iio 0) := by
  have href := hP.reflected.signMassConst_le_rho_sq_mul_pos_prob
  rw [thirdAbsoluteMoment_reflectedLaw, reflectedLaw_coe,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi] at href
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
    ext x
    simp
  rwa [hpre] at href

/-- Strict rational lower bound `11261 / 25000 < ρ^2 * P(X < 0)` (`C67`, `C68`). -/
theorem StandardizedLaw.neg_prob_mul_rho_sq_gt_rational {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (11261 / 25000 : ℝ) < (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Set.Iio 0) :=
  lt_of_lt_of_le certConstSignMass_lower hP.signMassConst_le_rho_sq_mul_neg_prob

/-! ## Part (ii): Inward-budget profile `I(p, s, d)` and its scalar consequences (`C69`–`C71`) -/

/-- Inward-budget cubic lower-bound profile
`I(p, s, d) = (v (1 - 2 v) + (3 p - d) s + s^2 / ((1 - p) d)) / (v + s)^{3/2}`
with `v = p (1 - p)` at manuscript anchor `j:local:ext:inward-I`. -/
def inwardBudgetI (p s d : ℝ) : ℝ :=
  let v := p * (1 - p)
  (v * (1 - 2 * v) + (3 * p - d) * s + s ^ 2 / ((1 - p) * d)) /
    (v + s) ^ (3 / 2 : ℝ)

/-- Cell slope lower bound `f = 6 l - 3 l^2 - d - 3/2` in Lemma `j:local:sign-mass`(ii). -/
def inwardSlopeF (l d : ℝ) : ℝ :=
  6 * l - 3 * l ^ 2 - d - 3 / 2

/-- Second-order floor `B = 2 l / d - 3 u / 2` in `j:local:ext:inward-deficit`. -/
def inwardFloorB (l u d : ℝ) : ℝ :=
  2 * l / d - 3 * u / 2

/-- Quadratic coefficient floor
`G = 1 / ((1 - l) d) - 3 (1 - 2 l (1 - l)) / (8 l (1 - l))`
in `j:local:ext:inward-quadratic`. -/
def inwardFloorG (l d : ℝ) : ℝ :=
  1 / ((1 - l) * d) - 3 * (1 - 2 * l * (1 - l)) / (8 * l * (1 - l))

/-- At zero noise budget `s = 0`, `I(p, 0, d) = rhoB p` for every `p ∈ (0, 1)`. -/
theorem inwardBudgetI_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (d : ℝ) :
    inwardBudgetI p 0 d = rhoB p := by
  unfold inwardBudgetI rhoB
  dsimp only
  have hv : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp
  have hsqrt : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hv
  simp only [mul_zero, add_zero, sq, zero_div]
  rw [rpow_three_halves_eq_mul_sqrt hv.le]
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne', hsqrt.ne']

/-- `p ↦ p (1 - p)` is nondecreasing on `(-∞, 1/2]`. -/
theorem mul_one_sub_mono_Iic_half {p₁ p₂ : ℝ} (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1 / 2) :
    p₁ * (1 - p₁) ≤ p₂ * (1 - p₂) := by
  have hfac : p₂ * (1 - p₂) - p₁ * (1 - p₁) = (p₂ - p₁) * (1 - p₁ - p₂) := by ring
  nlinarith

/-- `rhoB` is nonincreasing on `(0, 1/2]`. -/
theorem rhoB_antitone_Ioc_half {p₁ p₂ : ℝ}
    (hp1 : 0 < p₁) (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1 / 2) :
    rhoB p₂ ≤ rhoB p₁ := by
  unfold rhoB
  set v₁ := p₁ * (1 - p₁)
  set v₂ := p₂ * (1 - p₂)
  have hv1_pos : 0 < v₁ := mul_pos hp1 (by linarith)
  have hv12 : v₁ ≤ v₂ := mul_one_sub_mono_Iic_half hp12 hp2
  have hv2_pos : 0 < v₂ := lt_of_lt_of_le hv1_pos hv12
  have hv2_le : v₂ ≤ 1 / 4 := by
    dsimp [v₂]
    nlinarith [sq_nonneg (p₂ - 1 / 2)]
  have hsqrt1 : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hv1_pos
  have hsqrt2 : 0 < Real.sqrt v₂ := Real.sqrt_pos.mpr hv2_pos
  have hsqrt_le : Real.sqrt v₁ ≤ Real.sqrt v₂ := Real.sqrt_le_sqrt hv12
  have hlhs : (1 - 2 * p₂ * (1 - p₂)) / Real.sqrt v₂ = (1 - 2 * v₂) / Real.sqrt v₂ := by
    dsimp [v₂]; ring
  have hrhs : (1 - 2 * p₁ * (1 - p₁)) / Real.sqrt v₁ = (1 - 2 * v₁) / Real.sqrt v₁ := by
    dsimp [v₁]; ring
  rw [hlhs, hrhs]
  calc
    (1 - 2 * v₂) / Real.sqrt v₂ ≤ (1 - 2 * v₁) / Real.sqrt v₂ :=
      div_le_div_of_nonneg_right (by linarith) hsqrt2.le
    _ ≤ (1 - 2 * v₁) / Real.sqrt v₁ :=
      div_le_div_of_nonneg_left (by linarith) hsqrt1 hsqrt_le

/-- **Lemma `j:local:sign-mass`(ii), inward-budget inequality (`j:local:ext:inward-I`):**
for any standardized Borel probability law `P` with `p = P(X > 0) ≤ 1/2` whose centered
canonical sign noises satisfy `U_0 ≤ a_0` and `-a_1 ≤ U_1` a.e. with `a_0 + a_1 ≤ d`
(`0 < d`), the third absolute moment satisfies `I(p, s, d) ≤ ρ` where
`s = signNoiseBudget P`. No strictness on `a_0, a_1 > 0` or absence of a zero atom is required. -/
theorem StandardizedLaw.thirdAbsoluteMoment_ge_inwardBudgetI {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (hp_half : (P (Set.Ioi 0) : ℝ) ≤ 1 / 2)
    {a₀ a₁ d : ℝ} (hd : 0 < d) (hinward : a₀ + a₁ ≤ d)
    (hBound₀ : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hBound₁ : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u) :
    inwardBudgetI (P (Set.Ioi 0) : ℝ) (Mixture.signNoiseBudget P) d ≤
      thirdAbsoluteMoment P := by
  have hw_raw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Set.Ioi 0) : ℝ)
  set q : ℝ := (P (Set.Ioi 0)ᶜ : ℝ)
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp_ioo
  have hp_pos : 0 < p := hp_ioo.1
  have hw : q + p = 1 := hw_raw
  have hq_eq : q = 1 - p := by linarith
  have hp_le_q : p ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hqd_pos : 0 < q * d := mul_pos hq_pos hd
  set s₀ : ℝ := ∫ u : ℝ, u ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ u : ℝ, u ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ u : ℝ, u ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ u : ℝ, u ^ 3 ∂Mixture.positiveSignNoise P
  set s : ℝ := Mixture.signNoiseBudget P
  have hs_eq : s = q * s₀ + p * s₁ := rfl
  have hs0_nn : 0 ≤ s₀ := integral_nonneg fun _ => sq_nonneg _
  have hs1_nn : 0 ≤ s₁ := integral_nonneg fun _ => sq_nonneg _
  have ha0_nn : 0 ≤ a₀ := by
    have hc0 := (Mixture.signNoises_centered hP).1
    have hconst : (∫ _ : ℝ, a₀ ∂Mixture.negativeSignNoise P) = a₀ := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hle := integral_mono_ae (Mixture.signNoises_integrable hP).1
      (integrable_const a₀) hBound₀
    linarith
  have ha1_nn : 0 ≤ a₁ := by
    have hc1 := (Mixture.signNoises_centered hP).2
    have hconst : (∫ _ : ℝ, (-a₁) ∂Mixture.positiveSignNoise P) = -a₁ := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hle := integral_mono_ae (integrable_const (-a₁))
      (Mixture.signNoises_integrable hP).2 hBound₁
    linarith
  have ha0_le_d : a₀ ≤ d := by linarith
  have ha1_le_d : a₁ ≤ d := by linarith
  have hqa_le_qd : q * a₀ + p * a₁ ≤ q * d := by
    nlinarith
  set k : ℝ := s / (q * d)
  have hmu0 : (2 * k - a₀) * s₀ - a₀ * k ^ 2 ≤ -μ₀ := by
    have hae : ∀ᵐ u ∂Mixture.negativeSignNoise P, 0 ≤ (a₀ - u) * (u + k) ^ 2 := by
      filter_upwards [hBound₀] with u hu
      exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
    have hexp : (fun u : ℝ => (a₀ - u) * (u + k) ^ 2) =
        fun u : ℝ => ((-u ^ 3 + (a₀ - 2 * k) * u ^ 2) + (2 * a₀ * k - k ^ 2) * u) +
          a₀ * k ^ 2 := by
      funext u; ring
    have hi3 : Integrable (fun u : ℝ => -u ^ 3) (Mixture.negativeSignNoise P) :=
      (Mixture.signNoises_integrable_cube hP).1.neg
    have hi2 : Integrable (fun u : ℝ => (a₀ - 2 * k) * u ^ 2) (Mixture.negativeSignNoise P) :=
      (Mixture.signNoises_integrable_sq hP).1.const_mul _
    have hi32 : Integrable (fun u : ℝ => -u ^ 3 + (a₀ - 2 * k) * u ^ 2)
        (Mixture.negativeSignNoise P) := hi3.add hi2
    have hi1 : Integrable (fun u : ℝ => (2 * a₀ * k - k ^ 2) * u) (Mixture.negativeSignNoise P) :=
      (Mixture.signNoises_integrable hP).1.const_mul _
    have hi321 : Integrable
        (fun u : ℝ => (-u ^ 3 + (a₀ - 2 * k) * u ^ 2) + (2 * a₀ * k - k ^ 2) * u)
        (Mixture.negativeSignNoise P) := hi32.add hi1
    have hnn : 0 ≤ ∫ u : ℝ, (a₀ - u) * (u + k) ^ 2 ∂Mixture.negativeSignNoise P :=
      integral_nonneg_of_ae hae
    rw [hexp, integral_add hi321 (integrable_const _),
      integral_add hi32 hi1, integral_add hi3 hi2,
      integral_neg, integral_const_mul, integral_const_mul,
      (Mixture.signNoises_centered hP).1, mul_zero, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
    change 0 ≤ -μ₀ + (a₀ - 2 * k) * s₀ + a₀ * k ^ 2 at hnn
    linarith
  have hmu1 : (2 * k - a₁) * s₁ - a₁ * k ^ 2 ≤ μ₁ := by
    have hae : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ (u + a₁) * (u - k) ^ 2 := by
      filter_upwards [hBound₁] with u hu
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hexp : (fun u : ℝ => (u + a₁) * (u - k) ^ 2) =
        fun u : ℝ => ((u ^ 3 + (a₁ - 2 * k) * u ^ 2) + (k ^ 2 - 2 * a₁ * k) * u) +
          a₁ * k ^ 2 := by
      funext u; ring
    have hi3 : Integrable (fun u : ℝ => u ^ 3) (Mixture.positiveSignNoise P) :=
      (Mixture.signNoises_integrable_cube hP).2
    have hi2 : Integrable (fun u : ℝ => (a₁ - 2 * k) * u ^ 2) (Mixture.positiveSignNoise P) :=
      (Mixture.signNoises_integrable_sq hP).2.const_mul _
    have hi32 : Integrable (fun u : ℝ => u ^ 3 + (a₁ - 2 * k) * u ^ 2)
        (Mixture.positiveSignNoise P) := hi3.add hi2
    have hi1 : Integrable (fun u : ℝ => (k ^ 2 - 2 * a₁ * k) * u) (Mixture.positiveSignNoise P) :=
      (Mixture.signNoises_integrable hP).2.const_mul _
    have hi321 : Integrable
        (fun u : ℝ => (u ^ 3 + (a₁ - 2 * k) * u ^ 2) + (k ^ 2 - 2 * a₁ * k) * u)
        (Mixture.positiveSignNoise P) := hi32.add hi1
    have hnn : 0 ≤ ∫ u : ℝ, (u + a₁) * (u - k) ^ 2 ∂Mixture.positiveSignNoise P :=
      integral_nonneg_of_ae hae
    rw [hexp, integral_add hi321 (integrable_const _),
      integral_add hi32 hi1, integral_add hi3 hi2,
      integral_const_mul, integral_const_mul,
      (Mixture.signNoises_centered hP).2, mul_zero, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
    change 0 ≤ μ₁ + (a₁ - 2 * k) * s₁ + a₁ * k ^ 2 at hnn
    linarith
  have hcub : 2 * k * s - (q * a₀ * s₀ + p * a₁ * s₁) - (q * d) * k ^ 2 ≤ -q * μ₀ + p * μ₁ := by
    have h1 : q * ((2 * k - a₀) * s₀ - a₀ * k ^ 2) ≤ q * (-μ₀) :=
      mul_le_mul_of_nonneg_left hmu0 hq_pos.le
    have h2 : p * ((2 * k - a₁) * s₁ - a₁ * k ^ 2) ≤ p * μ₁ :=
      mul_le_mul_of_nonneg_left hmu1 hp_pos.le
    have h3 : (q * a₀ + p * a₁) * k ^ 2 ≤ (q * d) * k ^ 2 :=
      mul_le_mul_of_nonneg_right hqa_le_qd (sq_nonneg k)
    rw [hs_eq]
    linarith
  have hlin : (3 * p - d) * s ≤ 3 * p * q * (s₀ + s₁) - (q * a₀ * s₀ + p * a₁ * s₁) := by
    rw [hs_eq]
    have h0 : q * (3 * p - d) * s₀ ≤ q * (3 * p - a₀) * s₀ := by
      have hqs0 : 0 ≤ q * s₀ := mul_nonneg hq_pos.le hs0_nn
      nlinarith [hqs0]
    have h1 : p * (3 * p - d) * s₁ ≤ p * (3 * q - a₁) * s₁ := by
      have hps1 : 0 ≤ p * s₁ := mul_nonneg hp_pos.le hs1_nn
      nlinarith [hps1]
    linarith
  have hk_eval : 2 * k * s - (q * d) * k ^ 2 = s ^ 2 / (q * d) := by
    dsimp [k]
    field_simp [hqd_pos.ne']
    ring
  have hnum : p * q * (1 - 2 * (p * q)) + (3 * p - d) * s + s ^ 2 / (q * d) ≤
      p * q * (1 - 2 * p * q) + 3 * p * q * (s₀ + s₁) - q * μ₀ + p * μ₁ := by
    linarith
  have hformula := Mixture.thirdAbsoluteMoment_eq_noise_formula hP
  dsimp only at hformula
  change thirdAbsoluteMoment P =
    (p * q * (1 - 2 * p * q) + 3 * p * q * (s₀ + s₁) - q * μ₀ + p * μ₁) /
      (Real.sqrt (Mixture.signTotalVariance P)) ^ 3 at hformula
  unfold inwardBudgetI
  dsimp only
  change (p * (1 - p) * (1 - 2 * (p * (1 - p))) + (3 * p - d) * s + s ^ 2 / ((1 - p) * d)) /
    (p * (1 - p) + s) ^ (3 / 2 : ℝ) ≤ thirdAbsoluteMoment P
  rw [← hq_eq]
  have htv_eq : p * q + s = Mixture.signTotalVariance P := rfl
  have htv_pos : 0 < Mixture.signTotalVariance P := Mixture.signTotalVariance_pos hP
  have hden_eq : (p * q + s) ^ (3 / 2 : ℝ) = (Real.sqrt (Mixture.signTotalVariance P)) ^ 3 := by
    rw [htv_eq, rpow_three_halves_eq_mul_sqrt htv_pos.le]
    calc Mixture.signTotalVariance P * Real.sqrt (Mixture.signTotalVariance P)
        = (Real.sqrt (Mixture.signTotalVariance P)) ^ 2 *
            Real.sqrt (Mixture.signTotalVariance P) := by rw [Real.sq_sqrt htv_pos.le]
      _ = (Real.sqrt (Mixture.signTotalVariance P)) ^ 3 := by ring
  have hden_pos : 0 < (Real.sqrt (Mixture.signTotalVariance P)) ^ 3 :=
    pow_pos (Real.sqrt_pos.mpr htv_pos) 3
  rw [hden_eq, hformula]
  exact div_le_div_of_nonneg_right hnum hden_pos.le

/-- Exact `s`-derivative of `inwardBudgetI p · d` via `C69` (`CERT-ATLAS-A15-INWARD-DERIV`):
`(v + s)^{5/2} ∂_s I(p, s, d) = v (6 p - 3 p^2 - d - 3/2) + (2 p / d - (3 p - d)/2) s + s^2 / (2 q d)`. -/
theorem hasDerivAt_inwardBudgetI {p s d : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 < d) (hs : 0 < p * (1 - p) + s) :
    let q := 1 - p
    let v := p * (1 - p)
    HasDerivAt (fun x : ℝ => inwardBudgetI p x d)
      ((v * (6 * p - 3 * p ^ 2 - d - 3 / 2) +
          (2 * p / d - (3 * p - d) / 2) * s + s ^ 2 / (2 * q * d)) /
        (v + s) ^ (5 / 2 : ℝ)) s := by
  dsimp only
  set q := 1 - p
  set v := p * (1 - p)
  have hq : 0 < q := sub_pos.mpr hp.2
  have hqd : 0 < q * d := mul_pos hq hd
  set N : ℝ → ℝ := fun x => q * d * v * (1 - 2 * v) + q * d * (3 * p - d) * x + x ^ 2
  set D : ℝ → ℝ := fun x => (v + x) ^ (3 / 2 : ℝ)
  have hfun_eq : (fun x : ℝ => inwardBudgetI p x d) =
      fun x : ℝ => (1 / (q * d)) * (N x / D x) := by
    funext x
    have hnum_div : v * (1 - 2 * v) + (3 * p - d) * x + x ^ 2 / (q * d) = N x / (q * d) := by
      dsimp [N]
      field_simp [hq.ne', hd.ne']
    unfold inwardBudgetI
    dsimp only
    change (v * (1 - 2 * v) + (3 * p - d) * x + x ^ 2 / (q * d)) / D x = _
    rw [hnum_div]
    ring
  rw [hfun_eq]
  have hx1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id' s
  have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    have h : (fun x : ℝ => x ^ 2) = (fun x : ℝ => x) * (fun x : ℝ => x) := by
      ext x; simp only [Pi.mul_apply]; ring
    rw [h]
    exact (hx1.mul hx1).congr_deriv (by ring)
  have hN : HasDerivAt N (q * d * (3 * p - d) + 2 * s) s := by
    dsimp [N]
    have hlin : HasDerivAt (fun x : ℝ => q * d * (3 * p - d) * x) (q * d * (3 * p - d)) s :=
      (hx1.const_mul (q * d * (3 * p - d))).congr_deriv (by ring)
    have hc : HasDerivAt (fun _ : ℝ => q * d * v * (1 - 2 * v)) 0 s :=
      hasDerivAt_const s _
    exact ((hc.add hlin).add hx2).congr_deriv (by ring)
  have hadd : HasDerivAt (fun x : ℝ => v + x) 1 s :=
    ((hasDerivAt_const s v).add hx1).congr_deriv (by ring)
  have hD : HasDerivAt D ((3 / 2 : ℝ) * (v + s) ^ (1 / 2 : ℝ)) s := by
    dsimp [D]
    refine (hadd.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hs.ne')).congr_deriv ?_
    have hexp : (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  have hDs_pos : 0 < D s := Real.rpow_pos_of_pos hs (3 / 2 : ℝ)
  have hquot : HasDerivAt (fun x : ℝ => (1 / (q * d)) * (N x / D x))
      ((1 / (q * d)) * (((q * d * (3 * p - d) + 2 * s) * D s -
        N s * ((3 / 2 : ℝ) * (v + s) ^ (1 / 2 : ℝ))) / (D s) ^ 2)) s :=
    (hN.div hD hDs_pos.ne').const_mul (1 / (q * d))
  refine hquot.congr_deriv ?_
  set u := v + s
  have hu_pos : 0 < u := hs
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hu12 : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm
  have hu32 : D s = u * Real.sqrt u := rpow_three_halves_eq_mul_sqrt hu_pos.le
  have hu52 : u ^ (5 / 2 : ℝ) = u ^ 2 * Real.sqrt u :=
    rpow_five_halves_eq_sq_mul_sqrt hu_pos.le
  have hDsq : (D s) ^ 2 = u ^ 3 := by
    rw [hu32]
    calc (u * Real.sqrt u) ^ 2 = u ^ 2 * (Real.sqrt u) ^ 2 := by ring
      _ = u ^ 2 * u := by rw [Real.sq_sqrt hu_pos.le]
      _ = u ^ 3 := by ring
  rw [hDsq, hu32, hu12, hu52]
  have hid := certAtlasA15InwardDeriv p s d
  dsimp only at hid
  have hnum_fac : (q * d * (3 * p - d) + 2 * s) * (u * Real.sqrt u) -
      N s * ((3 / 2 : ℝ) * Real.sqrt u) =
      Real.sqrt u * (q * d * v * (6 * p - 3 * p ^ 2 - d - 3 / 2) +
        q * (2 * p - (1 / 2 : ℝ) * (3 * p - d) * d) * s + (1 / 2 : ℝ) * s ^ 2) := by
    dsimp [N, u, q, v]
    linear_combination Real.sqrt (p * (1 - p) + s) * hid
  rw [hnum_fac]
  have hu3_eq : u ^ 3 = u ^ 2 * (Real.sqrt u) ^ 2 := by
    rw [Real.sq_sqrt hu_pos.le]
    ring
  rw [hu3_eq]
  field_simp [hq.ne', hd.ne', hu_pos.ne', hsqrt_pos.ne']

/-- Certified floor `5 / 4 ≤ inwardFloorB l u d` for `0 < d ≤ l` and `u ≤ 1 / 2` (`C70`). -/
theorem inwardFloorB_ge_five_fourths {l u d : ℝ}
    (hd : 0 < d) (hdl : d ≤ l) (hu : u ≤ 1 / 2) :
    (5 / 4 : ℝ) ≤ inwardFloorB l u d := by
  unfold inwardFloorB
  have hid := certAtlasA15BFloor l u d
  have hdiff : 2 * l / d - 3 * u / 2 - 5 / 4 =
      (2 * l - ((3 / 2 : ℝ) * u * d + (5 / 4 : ℝ) * d)) / d := by
    field_simp [hd.ne']
    ring
  have hnn : 0 ≤ 2 * (l - d) + (3 / 4 : ℝ) * d * (1 - 2 * u) := by
    nlinarith
  have hdiv : 0 ≤ (2 * l - ((3 / 2 : ℝ) * u * d + (5 / 4 : ℝ) * d)) / d := by
    rw [hid]
    exact div_nonneg hnn hd.le
  linarith

/-- Certified floor `5 / (8 l (1 - l)) + 3 / 4 ≤ inwardFloorG l d` for `0 < d ≤ l < 1` (`C71`). -/
theorem inwardFloorG_ge {l d : ℝ}
    (hd : 0 < d) (hdl : d ≤ l) (hl1 : l < 1) :
    5 / (8 * l * (1 - l)) + 3 / 4 ≤ inwardFloorG l d := by
  unfold inwardFloorG
  have hl_pos : 0 < l := lt_of_lt_of_le hd hdl
  have hql_pos : 0 < 1 - l := sub_pos.mpr hl1
  have hden : 0 < 8 * l * (1 - l) * d := by positivity
  have hid := certAtlasA15GFloor l d
  have hdiff : (1 / ((1 - l) * d) - 3 * (1 - 2 * l * (1 - l)) / (8 * l * (1 - l))) -
      (5 / (8 * l * (1 - l)) + 3 / 4) =
      ((8 * l - 3 * d * (1 - 2 * l * (1 - l))) - (5 * d + 6 * l * (1 - l) * d)) /
        (8 * l * (1 - l) * d) := by
    field_simp [hl_pos.ne', hql_pos.ne', hd.ne']
    ring
  have hdiv : 0 ≤ ((8 * l - 3 * d * (1 - 2 * l * (1 - l))) - (5 * d + 6 * l * (1 - l) * d)) /
      (8 * l * (1 - l) * d) := by
    rw [hid]
    exact div_nonneg (by linarith) hden.le
  linarith

/-- Strict positivity `0 < inwardFloorG l d` for `0 < d ≤ l < 1` (`C71`). -/
theorem inwardFloorG_pos {l d : ℝ}
    (hd : 0 < d) (hdl : d ≤ l) (hl1 : l < 1) :
    0 < inwardFloorG l d := by
  have hl_pos : 0 < l := lt_of_lt_of_le hd hdl
  have hql_pos : 0 < 1 - l := sub_pos.mpr hl1
  have hfloor : 0 < 5 / (8 * l * (1 - l)) + 3 / 4 := by positivity
  exact lt_of_lt_of_le hfloor (inwardFloorG_ge hd hdl hl1)

/-- Second-order Taylor upper bound `(v + s)^{3/2} ≤ v^{3/2} + (3/2) √v s + (3/8) s^2 / √v`
for `0 < v` and `0 ≤ s` (negative third derivative of `x ↦ x^{3/2}`). -/
theorem rpow_three_halves_add_le_quadratic {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) :
    (v + s) ^ (3 / 2 : ℝ) ≤
      v ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt v * s + (3 / 8 : ℝ) * s ^ 2 / Real.sqrt v := by
  have hvs : 0 < v + s := by linarith
  have hsqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  rw [rpow_three_halves_eq_mul_sqrt hvs.le, rpow_three_halves_eq_mul_sqrt hv.le]
  have hrhs_eq : v * Real.sqrt v + (3 / 2 : ℝ) * Real.sqrt v * s +
      (3 / 8 : ℝ) * s ^ 2 / Real.sqrt v =
      (v ^ 2 + (3 / 2 : ℝ) * v * s + (3 / 8 : ℝ) * s ^ 2) / Real.sqrt v := by
    have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
    field_simp [hsqrt.ne']
    rw [hsq]
  rw [hrhs_eq, le_div_iff₀ hsqrt]
  set L := (v + s) * Real.sqrt (v + s) * Real.sqrt v
  set R := v ^ 2 + (3 / 2 : ℝ) * v * s + (3 / 8 : ℝ) * s ^ 2
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hL_sq : L ^ 2 = v * (v + s) ^ 3 := by
    dsimp [L]
    calc ((v + s) * Real.sqrt (v + s) * Real.sqrt v) ^ 2
        = (v + s) ^ 2 * (Real.sqrt (v + s)) ^ 2 * (Real.sqrt v) ^ 2 := by ring
      _ = (v + s) ^ 2 * (v + s) * v := by rw [Real.sq_sqrt hvs.le, Real.sq_sqrt hv.le]
      _ = v * (v + s) ^ 3 := by ring
  have hdiff_sq : R ^ 2 - L ^ 2 = (1 / 8 : ℝ) * v * s ^ 3 + (9 / 64 : ℝ) * s ^ 4 := by
    rw [hL_sq]
    dsimp [R]
    ring
  have hsq_le : L ^ 2 ≤ R ^ 2 := by
    have hnn : 0 ≤ (1 / 8 : ℝ) * v * s ^ 3 + (9 / 64 : ℝ) * s ^ 4 := by positivity
    linarith
  nlinarith

/-- Monotonicity of `p ↦ inwardSlopeF p d` on `(-∞, 1]`. -/
theorem inwardSlopeF_mono {l p : ℝ} (hlp : l ≤ p) (hp : p ≤ 1) (d : ℝ) :
    inwardSlopeF l d ≤ inwardSlopeF p d := by
  unfold inwardSlopeF
  have hfac : (6 * p - 3 * p ^ 2 - d - 3 / 2) - (6 * l - 3 * l ^ 2 - d - 3 / 2) =
      3 * (p - l) * (2 - p - l) := by ring
  nlinarith

/-- Monotonicity of `p ↦ inwardFloorG p d` on `(0, 1/2]` for `0 < d` (`C71`). -/
theorem inwardFloorG_mono {l p d : ℝ}
    (hl : 0 < l) (hlp : l ≤ p) (hp : p ≤ 1 / 2) (hd : 0 < d) :
    inwardFloorG l d ≤ inwardFloorG p d := by
  have hp_pos : 0 < p := lt_of_lt_of_le hl hlp
  have hqp : 0 < 1 - p := by linarith
  have hql : 0 < 1 - l := by linarith
  have hv_le : l * (1 - l) ≤ p * (1 - p) := mul_one_sub_mono_Iic_half hlp hp
  have hvl_pos : 0 < l * (1 - l) := mul_pos hl hql
  have hvp_pos : 0 < p * (1 - p) := mul_pos hp_pos hqp
  have hsplit : ∀ x : ℝ, x ≠ 0 → 1 - x ≠ 0 →
      inwardFloorG x d = 1 / ((1 - x) * d) - 3 / (8 * (x * (1 - x))) + 3 / 4 := by
    intro x hx hqx
    unfold inwardFloorG
    field_simp [hx, hqx, hd.ne']
    ring
  rw [hsplit l hl.ne' hql.ne', hsplit p hp_pos.ne' hqp.ne']
  have h1 : 1 / ((1 - l) * d) ≤ 1 / ((1 - p) * d) :=
    one_div_le_one_div_of_le (mul_pos hqp hd) (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  have h2 : 3 / (8 * (p * (1 - p))) ≤ 3 / (8 * (l * (1 - l))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- Key algebraic lower bound from the proof of Lemma `j:local:sign-mass`(ii):
for `0 < l ≤ p ≤ 1/2`, `0 < d`, and `0 ≤ s`,
`inwardSlopeF l d * s + inwardFloorG l d * s^2 ≤ (v + s)^{3/2} * (inwardBudgetI p s d - rhoB p)`. -/
theorem inwardBudgetI_sub_rhoB_mul_ge {l p s d : ℝ}
    (hl : 0 < l) (hlp : l ≤ p) (hp : p ≤ 1 / 2) (hd : 0 < d) (hs : 0 ≤ s) :
    inwardSlopeF l d * s + inwardFloorG l d * s ^ 2 ≤
      (p * (1 - p) + s) ^ (3 / 2 : ℝ) * (inwardBudgetI p s d - rhoB p) := by
  set v := p * (1 - p)
  set q := 1 - p
  have hp_pos : 0 < p := lt_of_lt_of_le hl hlp
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hv_pos : 0 < v := mul_pos hp_pos hq_pos
  have hv_le : v ≤ 1 / 4 := by
    dsimp [v]; nlinarith [sq_nonneg (p - 1 / 2)]
  have hvs_pos : 0 < v + s := by linarith
  have hden_pos : 0 < (v + s) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hvs_pos (3 / 2 : ℝ)
  have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hrho_nn : 0 ≤ rhoB p := (rhoB_pos_of_mem_Ioo ⟨hp_pos, by linarith⟩).le
  have hquad := mul_le_mul_of_nonneg_left (rpow_three_halves_add_le_quadratic hv_pos hs) hrho_nn
  have hquad_eval : rhoB p * (v ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt v * s +
      (3 / 8 : ℝ) * s ^ 2 / Real.sqrt v) =
      v * (1 - 2 * v) + (3 / 2 : ℝ) * (1 - 2 * v) * s +
        (3 * (1 - 2 * v) / (8 * v)) * s ^ 2 := by
    have hrho_eq : rhoB p = (1 - 2 * v) / Real.sqrt v := by
      unfold rhoB; dsimp [v]; ring
    rw [hrho_eq, rpow_three_halves_eq_mul_sqrt hv_pos.le]
    have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
    field_simp [hsqrt_pos.ne', hv_pos.ne']
    rw [hsq]
    ring
  rw [hquad_eval] at hquad
  have hprod : (v + s) ^ (3 / 2 : ℝ) * (inwardBudgetI p s d - rhoB p) =
      (v * (1 - 2 * v) + (3 * p - d) * s + s ^ 2 / (q * d)) -
        rhoB p * (v + s) ^ (3 / 2 : ℝ) := by
    unfold inwardBudgetI
    dsimp only
    change (v + s) ^ (3 / 2 : ℝ) *
      ((v * (1 - 2 * v) + (3 * p - d) * s + s ^ 2 / (q * d)) / (v + s) ^ (3 / 2 : ℝ) -
        rhoB p) = _
    field_simp [hden_pos.ne']
  have hp_rem : inwardSlopeF p d * s + inwardFloorG p d * s ^ 2 =
      (v * (1 - 2 * v) + (3 * p - d) * s + s ^ 2 / (q * d)) -
        (v * (1 - 2 * v) + (3 / 2 : ℝ) * (1 - 2 * v) * s +
          (3 * (1 - 2 * v) / (8 * v)) * s ^ 2) := by
    unfold inwardSlopeF inwardFloorG
    dsimp [v, q]
    field_simp [hp_pos.ne', hq_pos.ne', hd.ne']
    ring
  have hf_le : inwardSlopeF l d * s ≤ inwardSlopeF p d * s :=
    mul_le_mul_of_nonneg_right (inwardSlopeF_mono hlp (by linarith) d) hs
  have hG_le : inwardFloorG l d * s ^ 2 ≤ inwardFloorG p d * s ^ 2 :=
    mul_le_mul_of_nonneg_right (inwardFloorG_mono hl hlp hp hd) (sq_nonneg s)
  linarith

/-! ### Consequence 1: Nonnegative derivative (`f ≥ 0`) -/

/-- **Lemma `j:local:sign-mass`(ii), Consequence 1 (value bound):**
when `0 ≤ inwardSlopeF l d`, `rhoB u ≤ rhoB p ≤ inwardBudgetI p s d` on
`p ∈ [l, u] ⊆ (0, 1/2]`, `0 < d ≤ l`, `0 ≤ s`. -/
theorem inwardBudgetI_ge_rhoB_of_f_nonneg {l u p s d : ℝ}
    (hd : 0 < d) (hdl : d ≤ l) (hlp : l ≤ p) (hpu : p ≤ u) (hu : u ≤ 1 / 2)
    (hs : 0 ≤ s) (hf : 0 ≤ inwardSlopeF l d) :
    rhoB u ≤ rhoB p ∧ rhoB p ≤ inwardBudgetI p s d := by
  have hl_pos : 0 < l := lt_of_lt_of_le hd hdl
  have hp_pos : 0 < p := lt_of_lt_of_le hl_pos hlp
  refine ⟨rhoB_antitone_Ioc_half hp_pos hpu hu, ?_⟩
  have hrem := inwardBudgetI_sub_rhoB_mul_ge hl_pos hlp (hpu.trans hu) hd hs
  have hG_pos : 0 < inwardFloorG l d := inwardFloorG_pos hd hdl (by linarith)
  have hlhs_nn : 0 ≤ inwardSlopeF l d * s + inwardFloorG l d * s ^ 2 := by positivity
  have hvs_pos : 0 < p * (1 - p) + s :=
    add_pos_of_pos_of_nonneg (mul_pos hp_pos (by linarith)) hs
  have hden_pos : 0 < (p * (1 - p) + s) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hvs_pos (3 / 2 : ℝ)
  have hsub_nn : 0 ≤ inwardBudgetI p s d - rhoB p :=
    nonneg_of_mul_nonneg_right (le_trans hlhs_nn hrem) hden_pos
  linarith

/-- **Lemma `j:local:sign-mass`(ii), Consequence 1 (derivative floor):**
when `0 ≤ inwardSlopeF l d`, `p ∈ [l, u] ⊆ (0, 1/2]`, `0 < d ≤ l`, and `0 ≤ s ≤ S`,
`l (1 - l) f / (u (1 - u) + S)^{5/2} ≤ ∂_s I(p, s, d)`. -/
theorem deriv_inwardBudgetI_ge_of_f_nonneg {l u p s S d : ℝ}
    (hd : 0 < d) (hdl : d ≤ l) (hlp : l ≤ p) (hpu : p ≤ u) (hu : u ≤ 1 / 2)
    (hs : 0 ≤ s) (hsS : s ≤ S) (hf : 0 ≤ inwardSlopeF l d) :
    l * (1 - l) * inwardSlopeF l d / (u * (1 - u) + S) ^ (5 / 2 : ℝ) ≤
      deriv (fun x : ℝ => inwardBudgetI p x d) s := by
  have hl_pos : 0 < l := lt_of_lt_of_le hd hdl
  have hp_pos : 0 < p := lt_of_lt_of_le hl_pos hlp
  have hq_pos : 0 < 1 - p := by linarith
  have hv_pos : 0 < p * (1 - p) := mul_pos hp_pos hq_pos
  have hvs_pos : 0 < p * (1 - p) + s := by linarith
  rw [(hasDerivAt_inwardBudgetI ⟨hp_pos, by linarith⟩ hd hvs_pos).deriv]
  have hvl_le : l * (1 - l) ≤ p * (1 - p) := mul_one_sub_mono_Iic_half hlp (hpu.trans hu)
  have hvu_le : p * (1 - p) ≤ u * (1 - u) := mul_one_sub_mono_Iic_half hpu hu
  have hf_le : inwardSlopeF l d ≤ 6 * p - 3 * p ^ 2 - d - 3 / 2 :=
    inwardSlopeF_mono hlp (by linarith) d
  have hterm0 : l * (1 - l) * inwardSlopeF l d ≤
      p * (1 - p) * (6 * p - 3 * p ^ 2 - d - 3 / 2) :=
    mul_le_mul hvl_le hf_le hf hv_pos.le
  have hB : (5 / 4 : ℝ) ≤ inwardFloorB l u d := inwardFloorB_ge_five_fourths hd hdl hu
  have hlin_coef : inwardFloorB l u d ≤ 2 * p / d - (3 * p - d) / 2 := by
    unfold inwardFloorB
    have hdiff : (2 * p / d - (3 * p - d) / 2) - (2 * l / d - 3 * u / 2) =
        2 * (p - l) / d + 3 * (u - p) / 2 + d / 2 := by
      field_simp [hd.ne']
      ring
    have h1 : 0 ≤ 2 * (p - l) / d := div_nonneg (by linarith) hd.le
    linarith
  have hterm1 : 0 ≤ (2 * p / d - (3 * p - d) / 2) * s :=
    mul_nonneg (by linarith) hs
  have hterm2 : 0 ≤ s ^ 2 / (2 * (1 - p) * d) := by positivity
  have hnum_nn : 0 ≤ l * (1 - l) * inwardSlopeF l d :=
    mul_nonneg (mul_nonneg hl_pos.le (by linarith)) hf
  have hden_le : (p * (1 - p) + s) ^ (5 / 2 : ℝ) ≤ (u * (1 - u) + S) ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow hvs_pos.le (by linarith) (by norm_num)
  have hden_pos : 0 < (p * (1 - p) + s) ^ (5 / 2 : ℝ) :=
    Real.rpow_pos_of_pos hvs_pos (5 / 2 : ℝ)
  calc
    l * (1 - l) * inwardSlopeF l d / (u * (1 - u) + S) ^ (5 / 2 : ℝ)
      ≤ l * (1 - l) * inwardSlopeF l d / (p * (1 - p) + s) ^ (5 / 2 : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
    _ ≤ (p * (1 - p) * (6 * p - 3 * p ^ 2 - d - 3 / 2) +
          (2 * p / d - (3 * p - d) / 2) * s + s ^ 2 / (2 * (1 - p) * d)) /
        (p * (1 - p) + s) ^ (5 / 2 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le

/-! ### Consequence 2: Possible initial decrease (`j:local:ext:inward-deficit`, `C70`) -/

/-- **Lemma `j:local:sign-mass`(ii), Consequence 2 (`j:local:ext:inward-deficit`, `C70`):**
for any sign of `f = inwardSlopeF l d`, putting `a = max 0 (-f)` and `B = inwardFloorB l u d`
gives `rhoB u - a^2 / (2 B √(l (1 - l))) ≤ inwardBudgetI p s d` across
`p ∈ [l, u] ⊆ (0, 1/2]`, `0 < d ≤ l`, `0 ≤ s`. -/
theorem inwardBudgetI_ge_rhoB_sub_deficit {l u p s d : ℝ}
    (hd : 0 < d) (hdl : d ≤ l) (hlp : l ≤ p) (hpu : p ≤ u) (hu : u ≤ 1 / 2)
    (hs : 0 ≤ s) :
    let a := max 0 (-inwardSlopeF l d)
    let B := inwardFloorB l u d
    rhoB u - a ^ 2 / (2 * B * Real.sqrt (l * (1 - l))) ≤ inwardBudgetI p s d := by
  dsimp only
  set a := max 0 (-inwardSlopeF l d)
  set B := inwardFloorB l u d
  set v := p * (1 - p)
  have hl_pos : 0 < l := lt_of_lt_of_le hd hdl
  have hp_pos : 0 < p := lt_of_lt_of_le hl_pos hlp
  have hq_pos : 0 < 1 - p := by linarith
  have hv_pos : 0 < v := mul_pos hp_pos hq_pos
  have ha_nn : 0 ≤ a := le_max_left 0 _
  have hB_ge : (5 / 4 : ℝ) ≤ B := inwardFloorB_ge_five_fourths hd hdl hu
  have hB_pos : 0 < B := by linarith
  have hlin_coef : B ≤ 2 * p / d - (3 * p - d) / 2 := by
    dsimp [B]
    unfold inwardFloorB
    have hdiff : (2 * p / d - (3 * p - d) / 2) - (2 * l / d - 3 * u / 2) =
        2 * (p - l) / d + 3 * (u - p) / 2 + d / 2 := by
      field_simp [hd.ne']
      ring
    have h1 : 0 ≤ 2 * (p - l) / d := div_nonneg (by linarith) hd.le
    linarith
  have hf_ge_neg_a : -a ≤ 6 * p - 3 * p ^ 2 - d - 3 / 2 := by
    have h1 : -a ≤ inwardSlopeF l d := by
      have hm : -inwardSlopeF l d ≤ a := le_max_right 0 _
      linarith
    exact le_trans h1 (inwardSlopeF_mono hlp (by linarith) d)
  have hderiv_num_ge : ∀ x : ℝ, 0 ≤ x →
      -v * a + B * x ≤
        v * (6 * p - 3 * p ^ 2 - d - 3 / 2) +
          (2 * p / d - (3 * p - d) / 2) * x + x ^ 2 / (2 * (1 - p) * d) := by
    intro x hx
    have h0 : -v * a ≤ v * (6 * p - 3 * p ^ 2 - d - 3 / 2) := by
      nlinarith
    have h1 : B * x ≤ (2 * p / d - (3 * p - d) / 2) * x :=
      mul_le_mul_of_nonneg_right hlin_coef hx
    have h2 : 0 ≤ x ^ 2 / (2 * (1 - p) * d) := by positivity
    linarith
  set xStar : ℝ := v * a / B
  have hxStar_nn : 0 ≤ xStar := div_nonneg (mul_nonneg hv_pos.le ha_nn) hB_pos.le
  set Φ : ℝ → ℝ := fun x =>
    inwardBudgetI p x d + (v * a * x - B * x ^ 2 / 2) / v ^ (5 / 2 : ℝ)
  have hΦ_deriv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt Φ
        (deriv (fun t : ℝ => inwardBudgetI p t d) x + (v * a - B * x) / v ^ (5 / 2 : ℝ)) x := by
    intro x hx
    have hvx : 0 < v + x := by linarith
    have hI := hasDerivAt_inwardBudgetI ⟨hp_pos, by linarith⟩ hd hvx
    dsimp only at hI
    have hx1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
    have hx2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      have h : (fun t : ℝ => t ^ 2) = (fun t : ℝ => t) * (fun t : ℝ => t) := by
        ext t; simp only [Pi.mul_apply]; ring
      rw [h]
      exact (hx1.mul hx1).congr_deriv (by ring)
    have hquad : HasDerivAt (fun t : ℝ => (v * a * t - B * t ^ 2 / 2) / v ^ (5 / 2 : ℝ))
        ((v * a - B * x) / v ^ (5 / 2 : ℝ)) x := by
      have hnum : HasDerivAt (fun t : ℝ => v * a * t - B * t ^ 2 / 2) (v * a - B * x) x := by
        have hl1 : HasDerivAt (fun t : ℝ => v * a * t) (v * a) x :=
          (hx1.const_mul (v * a)).congr_deriv (by ring)
        have hl2 : HasDerivAt (fun t : ℝ => B * t ^ 2 / 2) (B * x) x := by
          have heq : (fun t : ℝ => B * t ^ 2 / 2) = fun t : ℝ => (B / 2) * t ^ 2 := by
            funext t; ring
          rw [heq]
          exact (hx2.const_mul (B / 2)).congr_deriv (by ring)
        exact hl1.sub hl2
      exact hnum.div_const (v ^ (5 / 2 : ℝ))
    rw [hI.deriv]
    exact hI.add hquad
  have hΦ_mono : MonotoneOn Φ (Set.Icc 0 xStar) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 xStar)
    · intro x hx
      exact (hΦ_deriv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      exact (hΦ_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := hx.1.le
      have hxs : x ≤ xStar := hx.2.le
      rw [(hΦ_deriv x hx0).deriv]
      have hvx : 0 < v + x := by linarith
      rw [(hasDerivAt_inwardBudgetI ⟨hp_pos, by linarith⟩ hd hvx).deriv]
      have hv52_pos : 0 < v ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hv_pos (5 / 2 : ℝ)
      have hvx52_pos : 0 < (v + x) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hvx (5 / 2 : ℝ)
      have hv52_le : v ^ (5 / 2 : ℝ) ≤ (v + x) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow hv_pos.le (by linarith) (by norm_num)
      have hva_nn : 0 ≤ v * a - B * x := by
        have hBx : B * x ≤ v * a := by
          have h1 : B * x ≤ B * (v * a / B) := mul_le_mul_of_nonneg_left hxs hB_pos.le
          have h2 : B * (v * a / B) = v * a := by field_simp [hB_pos.ne']
          linarith
        linarith
      have hdiv_le : (v * a - B * x) / (v + x) ^ (5 / 2 : ℝ) ≤
          (v * a - B * x) / v ^ (5 / 2 : ℝ) :=
        div_le_div_of_nonneg_left hva_nn hv52_pos hv52_le
      have hI_ge : -(v * a - B * x) / (v + x) ^ (5 / 2 : ℝ) ≤
          (v * (6 * p - 3 * p ^ 2 - d - 3 / 2) +
            (2 * p / d - (3 * p - d) / 2) * x + x ^ 2 / (2 * (1 - p) * d)) /
            (v + x) ^ (5 / 2 : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hvx52_pos.le
        have h := hderiv_num_ge x hx0
        linarith
      rw [neg_div] at hI_ge
      dsimp only [v] at hI_ge hdiv_le ⊢
      linarith
  have hΦ0 : Φ 0 = rhoB p := by
    dsimp [Φ]
    rw [inwardBudgetI_zero ⟨hp_pos, by linarith⟩ d]
    ring
  have hquad_cap : ∀ x : ℝ,
      (v * a * x - B * x ^ 2 / 2) / v ^ (5 / 2 : ℝ) ≤ a ^ 2 / (2 * B * Real.sqrt v) := by
    intro x
    have hv52_eq : v ^ (5 / 2 : ℝ) = v ^ 2 * Real.sqrt v :=
      rpow_five_halves_eq_sq_mul_sqrt hv_pos.le
    have hv52_pos : 0 < v ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hv_pos (5 / 2 : ℝ)
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hnum_le : v * a * x - B * x ^ 2 / 2 ≤ v ^ 2 * a ^ 2 / (2 * B) := by
      have hid : v ^ 2 * a ^ 2 / (2 * B) - (v * a * x - B * x ^ 2 / 2) =
          (B * x - v * a) ^ 2 / (2 * B) := by
        field_simp [hB_pos.ne']
        ring
      have hnn : 0 ≤ (B * x - v * a) ^ 2 / (2 * B) := by positivity
      linarith
    calc
      (v * a * x - B * x ^ 2 / 2) / v ^ (5 / 2 : ℝ)
        ≤ (v ^ 2 * a ^ 2 / (2 * B)) / v ^ (5 / 2 : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hv52_pos.le
      _ = a ^ 2 / (2 * B * Real.sqrt v) := by
          rw [hv52_eq]
          field_simp [hB_pos.ne', hv_pos.ne', hsqrt_pos.ne']
  have hp_bound : rhoB p - a ^ 2 / (2 * B * Real.sqrt v) ≤ inwardBudgetI p s d := by
    rcases le_total s xStar with hs_le | hs_ge
    · have h0s : Φ 0 ≤ Φ s :=
        hΦ_mono ⟨le_rfl, hxStar_nn⟩ ⟨hs, hs_le⟩ hs
      rw [hΦ0] at h0s
      dsimp [Φ] at h0s
      linarith [hquad_cap s]
    · have h0x : Φ 0 ≤ Φ xStar :=
        hΦ_mono ⟨le_rfl, hxStar_nn⟩ ⟨hxStar_nn, le_rfl⟩ hxStar_nn
      rw [hΦ0] at h0x
      dsimp [Φ] at h0x
      have hxStar_bound : rhoB p - a ^ 2 / (2 * B * Real.sqrt v) ≤ inwardBudgetI p xStar d := by
        linarith [hquad_cap xStar]
      have hI_mono : MonotoneOn (fun x : ℝ => inwardBudgetI p x d) (Set.Icc xStar s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc xStar s)
        · intro x hx
          have hvx : 0 < v + x := by linarith [hx.1]
          exact (hasDerivAt_inwardBudgetI ⟨hp_pos, by linarith⟩ hd hvx).continuousAt.continuousWithinAt
        · intro x hx
          have hvx : 0 < v + x := by linarith [(interior_subset hx).1]
          exact (hasDerivAt_inwardBudgetI ⟨hp_pos, by linarith⟩ hd hvx).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_ge : xStar ≤ x := hx.1.le
          have hx0 : 0 ≤ x := le_trans hxStar_nn hx_ge
          have hvx : 0 < v + x := by linarith
          rw [(hasDerivAt_inwardBudgetI ⟨hp_pos, by linarith⟩ hd hvx).deriv]
          have hvx52_pos : 0 < (v + x) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hvx (5 / 2 : ℝ)
          refine div_nonneg ?_ hvx52_pos.le
          have hBx : v * a ≤ B * x := by
            have h1 : B * (v * a / B) ≤ B * x := mul_le_mul_of_nonneg_left hx_ge hB_pos.le
            have h2 : B * (v * a / B) = v * a := by field_simp [hB_pos.ne']
            linarith
          linarith [hderiv_num_ge x hx0]
      have hxs : inwardBudgetI p xStar d ≤ inwardBudgetI p s d :=
        hI_mono ⟨le_rfl, hs_ge⟩ ⟨hs_ge, le_rfl⟩ hs_ge
      linarith
  have hrho_u : rhoB u ≤ rhoB p := rhoB_antitone_Ioc_half hp_pos hpu hu
  have hvl_pos : 0 < l * (1 - l) := mul_pos hl_pos (by linarith)
  have hvl_le : l * (1 - l) ≤ v := mul_one_sub_mono_Iic_half hlp (hpu.trans hu)
  have hdef_le : a ^ 2 / (2 * B * Real.sqrt v) ≤ a ^ 2 / (2 * B * Real.sqrt (l * (1 - l))) := by
    refine div_le_div_of_nonneg_left (sq_nonneg a) ?_ ?_
    · exact mul_pos (mul_pos (by norm_num) hB_pos) (Real.sqrt_pos.mpr hvl_pos)
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvl_le) (by positivity)
  linarith

/-! ### Consequence 3: Quadratic contraction under an acquired `ρ` ceiling (`j:local:ext:inward-quadratic`, `C71`) -/

/-- **Lemma `j:local:sign-mass`(ii), Consequence 3 (`j:local:ext:inward-quadratic`, `C71`):**
on `p ∈ [l, u] ⊆ (0, 1/2]`, `0 < d ≤ l`, and `0 ≤ s ≤ S`, whenever `inwardBudgetI p s d ≤ R`,
`inwardFloorG l d * s^2 + inwardSlopeF l d * s ≤ max 0 (R - rhoB u) * (u (1 - u) + S)^{3/2}`. -/
theorem inward_quadratic_contraction {l u p s S d R : ℝ}
    (hd : 0 < d) (hdl : d ≤ l) (hlp : l ≤ p) (hpu : p ≤ u) (hu : u ≤ 1 / 2)
    (hs : 0 ≤ s) (hsS : s ≤ S)
    (hR : inwardBudgetI p s d ≤ R) :
    inwardFloorG l d * s ^ 2 + inwardSlopeF l d * s ≤
      max 0 (R - rhoB u) * (u * (1 - u) + S) ^ (3 / 2 : ℝ) := by
  have hl_pos : 0 < l := lt_of_lt_of_le hd hdl
  have hp_pos : 0 < p := lt_of_lt_of_le hl_pos hlp
  have hrem := inwardBudgetI_sub_rhoB_mul_ge hl_pos hlp (hpu.trans hu) hd hs
  have hrho_u : rhoB u ≤ rhoB p := rhoB_antitone_Ioc_half hp_pos hpu hu
  set eps := max 0 (R - rhoB u)
  have heps_nn : 0 ≤ eps := le_max_left 0 _
  have hdiff_le : inwardBudgetI p s d - rhoB p ≤ eps := by
    have h1 : R - rhoB u ≤ eps := le_max_right 0 _
    linarith
  have hv_nn : 0 ≤ p * (1 - p) + s :=
    add_nonneg (mul_nonneg hp_pos.le (by linarith)) hs
  have hv_le : p * (1 - p) + s ≤ u * (1 - u) + S := by
    have hvu := mul_one_sub_mono_Iic_half hpu hu
    linarith
  have hrpow_nn : 0 ≤ (p * (1 - p) + s) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg hv_nn (3 / 2 : ℝ)
  have hrpow_le : (p * (1 - p) + s) ^ (3 / 2 : ℝ) ≤ (u * (1 - u) + S) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hv_nn hv_le (by norm_num)
  calc
    inwardFloorG l d * s ^ 2 + inwardSlopeF l d * s
      = inwardSlopeF l d * s + inwardFloorG l d * s ^ 2 := by ring
    _ ≤ (p * (1 - p) + s) ^ (3 / 2 : ℝ) * (inwardBudgetI p s d - rhoB p) := hrem
    _ ≤ (p * (1 - p) + s) ^ (3 / 2 : ℝ) * eps :=
        mul_le_mul_of_nonneg_left hdiff_le hrpow_nn
    _ ≤ (u * (1 - u) + S) ^ (3 / 2 : ℝ) * eps :=
        mul_le_mul_of_nonneg_right hrpow_le heps_nn
    _ = eps * (u * (1 - u) + S) ^ (3 / 2 : ℝ) := by ring

/-! ### Measure-level corollaries combining `j:local:ext:inward-I` with Consequences 1–3 -/

/-- Measure-level Consequence 1 (`f ≥ 0`): `rhoB u ≤ thirdAbsoluteMoment P` on `StandardizedLaw P`. -/
theorem StandardizedLaw.thirdAbsoluteMoment_ge_rhoB_of_inward_f_nonneg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {l u a₀ a₁ d : ℝ}
    (hd : 0 < d) (hdl : d ≤ l)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc l u) (hu : u ≤ 1 / 2)
    (hinward : a₀ + a₁ ≤ d)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hf : 0 ≤ inwardSlopeF l d) :
    rhoB u ≤ thirdAbsoluteMoment P := by
  have hI := hP.thirdAbsoluteMoment_ge_inwardBudgetI (hp.2.trans hu) hd hinward hBound₀ hBound₁
  have hsc := inwardBudgetI_ge_rhoB_of_f_nonneg hd hdl hp.1 hp.2 hu
    (Mixture.signNoiseBudget_nonneg P) hf
  exact le_trans hsc.1 (le_trans hsc.2 hI)

/-- Measure-level Consequence 2 (`j:local:ext:inward-deficit`, `C70`) on `StandardizedLaw P`. -/
theorem StandardizedLaw.thirdAbsoluteMoment_ge_rhoB_sub_inward_deficit
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {l u a₀ a₁ d : ℝ}
    (hd : 0 < d) (hdl : d ≤ l)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc l u) (hu : u ≤ 1 / 2)
    (hinward : a₀ + a₁ ≤ d)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x) :
    rhoB u - (max 0 (-inwardSlopeF l d)) ^ 2 /
        (2 * inwardFloorB l u d * Real.sqrt (l * (1 - l))) ≤
      thirdAbsoluteMoment P := by
  have hI := hP.thirdAbsoluteMoment_ge_inwardBudgetI (hp.2.trans hu) hd hinward hBound₀ hBound₁
  exact le_trans
    (inwardBudgetI_ge_rhoB_sub_deficit hd hdl hp.1 hp.2 hu (Mixture.signNoiseBudget_nonneg P))
    hI

/-- Measure-level Consequence 3 (`j:local:ext:inward-quadratic`, `C71`) on `StandardizedLaw P`. -/
theorem StandardizedLaw.signNoiseBudget_inward_quadratic_contraction
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {l u S a₀ a₁ d R : ℝ}
    (hd : 0 < d) (hdl : d ≤ l)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc l u) (hu : u ≤ 1 / 2)
    (hsS : Mixture.signNoiseBudget P ≤ S)
    (hinward : a₀ + a₁ ≤ d)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hrho : thirdAbsoluteMoment P ≤ R) :
    inwardFloorG l d * (Mixture.signNoiseBudget P) ^ 2 +
        inwardSlopeF l d * Mixture.signNoiseBudget P ≤
      max 0 (R - rhoB u) * (u * (1 - u) + S) ^ (3 / 2 : ℝ) := by
  have hI := hP.thirdAbsoluteMoment_ge_inwardBudgetI (hp.2.trans hu) hd hinward hBound₀ hBound₁
  exact inward_quadratic_contraction hd hdl hp.1 hp.2 hu
    (Mixture.signNoiseBudget_nonneg P) hsS (le_trans hI hrho)

end BerryEsseen
