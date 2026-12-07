module

public import BerryEsseen.Probability.Basic
public import Mathlib.Tactic.Ring

/-!
# The actual contaminated marginal

The measure is defined for every real parameter using nonnegative weights.
It is a probability measure on the stated interval `0 ≤ epsilon ≤ 1`.
All moment identities below retain that interval explicitly; their polynomial
right-hand sides alone do not identify a probability law outside it.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace BerryEsseen

def contaminatedMeasure (P : ProbabilityMeasure ℝ) (y ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ε) • (P : Measure ℝ) + ENNReal.ofReal ε • Measure.dirac y

instance contaminatedMeasure_isFinite (P : ProbabilityMeasure ℝ) (y ε : ℝ) :
    IsFiniteMeasure (contaminatedMeasure P y ε) := by
  unfold contaminatedMeasure
  have := (P : Measure ℝ).smul_finite (ENNReal.ofReal_ne_top : ENNReal.ofReal (1 - ε) ≠ ∞)
  have := (Measure.dirac y).smul_finite (ENNReal.ofReal_ne_top : ENNReal.ofReal ε ≠ ∞)
  infer_instance

theorem contaminatedMeasure_isProbability (P : ProbabilityMeasure ℝ) (y ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (contaminatedMeasure P y ε) := by
  constructor
  simp only [contaminatedMeasure, Measure.add_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε.2) hε.1]
  norm_num

def contaminatedLaw (P : ProbabilityMeasure ℝ) (y ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) : ProbabilityMeasure ℝ :=
  ⟨contaminatedMeasure P y ε, contaminatedMeasure_isProbability P y ε hε⟩

theorem contaminatedLaw_coe (P : ProbabilityMeasure ℝ) (y ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (contaminatedLaw P y ε hε : Measure ℝ) = contaminatedMeasure P y ε := rfl

theorem contaminatedMeasure_zero (P : ProbabilityMeasure ℝ) (y : ℝ) :
    contaminatedMeasure P y 0 = (P : Measure ℝ) := by simp [contaminatedMeasure]

theorem contaminatedMeasure_one (P : ProbabilityMeasure ℝ) (y : ℝ) :
    contaminatedMeasure P y 1 = Measure.dirac y := by simp [contaminatedMeasure]

theorem integrable_contaminatedMeasure {P : ProbabilityMeasure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (P : Measure ℝ)) (y ε : ℝ) :
    Integrable f (contaminatedMeasure P y ε) := by
  exact integrable_add_measure.mpr
    ⟨hf.smul_measure ENNReal.ofReal_ne_top,
      (integrable_dirac (by simp) : Integrable f (Measure.dirac y)).smul_measure ENNReal.ofReal_ne_top⟩

theorem integral_contaminatedMeasure {P : ProbabilityMeasure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (P : Measure ℝ)) (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, f x ∂contaminatedMeasure P y ε) =
      (1 - ε) * (∫ x, f x ∂(P : Measure ℝ)) + ε * f y := by
  rw [contaminatedMeasure, integral_add_measure
    (hf.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp) : Integrable f (Measure.dirac y)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hε.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2), smul_eq_mul]

def contaminationVariance (y ε : ℝ) : ℝ := 1 + ε * (y ^ 2 - 1) - ε ^ 2 * y ^ 2

theorem contaminationVariance_zero (y : ℝ) : contaminationVariance y 0 = 1 := by
  simp [contaminationVariance]

theorem contaminationVariance_factor (y ε : ℝ) :
    contaminationVariance y ε = (1 - ε) * (1 + ε * y ^ 2) := by
  unfold contaminationVariance
  ring

theorem contaminationVariance_pos (y ε : ℝ) (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    0 < contaminationVariance y ε := by
  rw [contaminationVariance_factor]
  exact mul_pos (sub_pos.mpr hε.2) (by nlinarith [mul_nonneg hε.1 (sq_nonneg y)])

theorem contaminationVariance_pos_eventually (y : ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < contaminationVariance y ε := by
  have hc : Continuous (contaminationVariance y) := by unfold contaminationVariance; fun_prop
  exact hc.continuousAt.eventually (by simpa [contaminationVariance] using
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)))

theorem StandardizedLaw.integral_contaminated_id {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x : ℝ, x ∂contaminatedMeasure P y ε) = ε * y := by
  rw [integral_contaminatedMeasure hP.integrable_id y ε hε, hP.mean_zero]
  ring

theorem StandardizedLaw.integrable_shift_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (a : ℝ) :
    Integrable (fun x : ℝ => (x - a) ^ 2) (P : Measure ℝ) := by
  have he : (fun x : ℝ => (x - a) ^ 2) = fun x => x ^ 2 - 2 * a * x + a ^ 2 := by
    funext x; ring
  rw [he]
  exact (hP.integrable_sq.sub (hP.integrable_id.const_mul (2 * a))).add (integrable_const _)

theorem StandardizedLaw.integral_shift_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (a : ℝ) :
    (∫ x : ℝ, (x - a) ^ 2 ∂(P : Measure ℝ)) = 1 + a ^ 2 := by
  have he : (fun x : ℝ => (x - a) ^ 2) = fun x => x ^ 2 - 2 * a * x + a ^ 2 := by
    funext x; ring
  rw [he, integral_add (f := fun x : ℝ => x ^ 2 - 2 * a * x)
    (g := fun _ : ℝ => a ^ 2)
    (hP.integrable_sq.sub (hP.integrable_id.const_mul (2 * a)))
    (integrable_const _), integral_sub (f := fun x : ℝ => x ^ 2)
    (g := fun x : ℝ => 2 * a * x) hP.integrable_sq (hP.integrable_id.const_mul (2 * a)),
    integral_const_mul, integral_const, hP.mean_zero, hP.second_moment_one]
  simp

theorem StandardizedLaw.integral_contaminated_centered_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x : ℝ, (x - ε * y) ^ 2 ∂contaminatedMeasure P y ε) =
      contaminationVariance y ε := by
  rw [integral_contaminatedMeasure (hP.integrable_shift_sq _) y ε hε,
    hP.integral_shift_sq]
  unfold contaminationVariance
  ring

end BerryEsseen
