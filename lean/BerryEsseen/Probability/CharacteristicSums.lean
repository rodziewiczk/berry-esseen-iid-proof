module

public import BerryEsseen.Analysis.FourierRemainderDefinitions
public import BerryEsseen.Probability.CompactMoments
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Characteristic Functions of Actual IID Sums and Sixth-Moment Integrability Cascades

This module provides the measure-theoretic characteristic-function identities and
moment-integrability cascades for Milestone A of the actual-law smooth-payoff Fourier
remainder campaign (`j:fourier:section`, `sections/fourier.tex`, lines 1722–1730):

1. **Actual sum characteristic functions:**
   - `charFun_rawSumLaw`: `charFun (rawSumLaw P n) t = marginalCharFun P t ^ n` via
     `ProbabilityTheory.charFun_map_sum_pi_eq_prod`.
   - `charFun_normalizedSumLaw` (`0 < n`):
     `charFun (normalizedSumLaw P n) t = marginalCharFun P (t / √n) ^ n`.
   - `charFun_standardGaussian`:
     `charFun (standardGaussian : Measure ℝ) t = Complex.exp (-((t : ℂ) ^ 2 / 2))` via
     `ProbabilityTheory.charFun_gaussianReal`.

2. **Sixth-moment integrability cascades:**
   - From `Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)`, derives integrability of
     `|x|^6`, `x^5`, `x^4` (reusing `integrable_abs_fifth_of_sixth`), and `|x|^k`, `x^k`,
     `MemLp id k (P : Measure ℝ)` for every `k ≤ 6`.
   - Discharges `Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)` and its cascade both under
     almost-everywhere bounded support (`integrable_sixth_of_ae_abs_le`) and for actual
     compactly supported score optimizers (`integrable_pow_of_attains`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BerryEsseen

/-! ## 1. Characteristic functions of actual sum laws and the standard Gaussian -/

/-- The characteristic function of the unnormalized `n`-fold iid sum `S_n` equals `f(t)^n`,
where `f(t) = marginalCharFun P t` (`sections/fourier.tex`, line 1724). -/
theorem charFun_rawSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    MeasureTheory.charFun (rawSumLaw P n) t = marginalCharFun P t ^ n := by
  unfold rawSumLaw rawSum marginalCharFun
  have hpi :=
    congr_fun (ProbabilityTheory.charFun_map_sum_pi_eq_prod (fun _ : Fin n => (P : Measure ℝ))) t
  simpa [Finset.prod_apply] using hpi

/-- For `0 < n`, the characteristic function of the normalized `n`-fold iid sum `S_n / √n`
equals `f(t / √n)^n`. -/
theorem charFun_normalizedSumLaw (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    MeasureTheory.charFun (normalizedSumLaw P n) t =
      marginalCharFun P (t / Real.sqrt (n : ℝ)) ^ n := by
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hraw := charFun_rawSumLaw P n (t / Real.sqrt (n : ℝ))
  rw [rawSumLaw_eq_map_normalizedSumLaw P hn, MeasureTheory.charFun_map_mul,
    mul_div_cancel₀ t hsqrt] at hraw
  exact hraw

/-- The characteristic function of `standardGaussian` is `exp(-t^2 / 2)`. -/
@[simp]
theorem charFun_standardGaussian (t : ℝ) :
    MeasureTheory.charFun (standardGaussian : Measure ℝ) t =
      Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  have hcoe : (standardGaussian : Measure ℝ) = gaussianReal 0 1 := by
    unfold standardGaussian
    exact Measure.coe_toProbabilityMeasure (gaussianReal 0 1)
  rw [hcoe, ProbabilityTheory.charFun_gaussianReal]
  congr 1
  simp

/-- Equivalent `marginalCharFun` form for `standardGaussian`. -/
@[simp]
theorem marginalCharFun_standardGaussian (t : ℝ) :
    marginalCharFun standardGaussian t = Complex.exp (-((t : ℂ) ^ 2 / 2)) :=
  charFun_standardGaussian t

/-! ## 2. Moment-integrability cascades from finite sixth moment -/

/-- Finite sixth moment implies integrability of `|x|^6`. -/
theorem integrable_abs_sixth_of_sixth {P : ProbabilityMeasure ℝ}
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => |x| ^ 6) (P : Measure ℝ) := by
  have heq : (fun x : ℝ => |x| ^ 6) = fun x : ℝ => x ^ 6 := by
    funext x
    have hid : |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
    rw [hid, sq_abs]
    ring
  rwa [heq]

/-- Finite sixth moment implies integrability of the signed fifth moment `x ↦ x^5`. -/
theorem integrable_fifth_of_sixth {P : ProbabilityMeasure ℝ}
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => x ^ 5) (P : Measure ℝ) :=
  integrable_fifth_of_abs_fifth (integrable_abs_fifth_of_sixth h6)

/-- Finite sixth moment implies integrability of the fourth moment `x ↦ x^4`. -/
theorem integrable_fourth_of_sixth {P : ProbabilityMeasure ℝ}
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
  integrable_fourth_of_abs_fifth (integrable_abs_fifth_of_sixth h6)

/-- Finite sixth moment implies `MemLp id 6 (P : Measure ℝ)`. -/
theorem memLp_id_six_of_sixth {P : ProbabilityMeasure ℝ}
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) :
    MemLp id 6 (P : Measure ℝ) := by
  rw [← integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
    (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)]
  have heq : (fun x : ℝ => ‖id x‖ ^ (6 : ℝ≥0∞).toReal) = fun x : ℝ => |x| ^ 6 := by
    funext x
    have h6r : (6 : ℝ≥0∞).toReal = (6 : ℕ) := by norm_num
    rw [id_eq, Real.norm_eq_abs, h6r, Real.rpow_natCast]
  rw [heq]
  exact integrable_abs_sixth_of_sixth h6

/-- Finite sixth moment implies `MemLp id k (P : Measure ℝ)` for every `k ≤ 6`. -/
theorem memLp_id_of_sixth {P : ProbabilityMeasure ℝ}
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) {k : ℕ} (hk : k ≤ 6) :
    MemLp id k (P : Measure ℝ) :=
  (memLp_id_six_of_sixth h6).mono_exponent (by exact_mod_cast hk)

/-- Finite sixth moment implies integrability of `|x|^k` for every `k ≤ 6`. -/
theorem integrable_abs_pow_of_sixth {P : ProbabilityMeasure ℝ}
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) {k : ℕ} (hk : k ≤ 6) :
    Integrable (fun x : ℝ => |x| ^ k) (P : Measure ℝ) := by
  have hm := (memLp_id_of_sixth h6 hk).integrable_norm_pow'
  simpa only [id_eq, Real.norm_eq_abs] using hm

/-- Finite sixth moment implies integrability of `x^k` for every `k ≤ 6`. -/
theorem integrable_pow_of_sixth {P : ProbabilityMeasure ℝ}
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) {k : ℕ} (hk : k ≤ 6) :
    Integrable (fun x : ℝ => x ^ k) (P : Measure ℝ) := by
  refine (integrable_abs_pow_of_sixth h6 hk).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-! ## 3. Discharging sixth-moment hypotheses under bounded support and attainment -/

/-- Almost-everywhere bounded support `|x| ≤ R` implies `MemLp id k (P : Measure ℝ)` for `k ≤ 6`
via `integrable_sixth_of_ae_abs_le`. -/
theorem memLp_id_of_ae_abs_le {P : ProbabilityMeasure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) {k : ℕ} (hk : k ≤ 6) :
    MemLp id k (P : Measure ℝ) :=
  memLp_id_of_sixth (integrable_sixth_of_ae_abs_le hsupp) hk

/-- Almost-everywhere bounded support `|x| ≤ R` implies integrability of `x^5`. -/
theorem integrable_fifth_of_ae_abs_le {P : ProbabilityMeasure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    Integrable (fun x : ℝ => x ^ 5) (P : Measure ℝ) :=
  integrable_fifth_of_sixth (integrable_sixth_of_ae_abs_le hsupp)

/-- Every standardized law attaining `optimalConstant n` at raw threshold `H` has finite sixth
moment (`Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)`), via `integrable_pow_of_attains`. -/
theorem integrable_sixth_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ) :=
  integrable_pow_of_attains hP n hn H hmax 6

/-- Sixth-moment cascade for score-attaining standardized laws: `x^4`, `|x|^5`, `x^5`, and
`MemLp id k` (`k ≤ 6`) are all integrable without any external support-radius assumption. -/
theorem integrable_fourth_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
  integrable_fourth_of_sixth (integrable_sixth_of_attains hP n hn H hmax)

theorem integrable_abs_fifth_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) :=
  integrable_abs_fifth_of_sixth (integrable_sixth_of_attains hP n hn H hmax)

theorem integrable_fifth_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    Integrable (fun x : ℝ => x ^ 5) (P : Measure ℝ) :=
  integrable_fifth_of_sixth (integrable_sixth_of_attains hP n hn H hmax)

theorem memLp_id_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    {k : ℕ} (hk : k ≤ 6) :
    MemLp id k (P : Measure ℝ) :=
  memLp_id_of_sixth (integrable_sixth_of_attains hP n hn H hmax) hk

end BerryEsseen
