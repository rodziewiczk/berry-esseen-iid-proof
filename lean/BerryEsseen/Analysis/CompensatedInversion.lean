module

public import BerryEsseen.Analysis.CompensatedSineKernel
public import BerryEsseen.Analysis.FourierRemainderDefinitions
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Atom-Safe Compensated Fourier Inversion (`j:fourier:inversion`)

This module formalizes Lemma `j:fourier:inversion` (`sections/fourier.tex`, lines 1734–1752):
for any pair of finite positive Borel measures `μ, ν : Measure ℝ` with equal total mass,
equal first moment, and finite second moments — and hence for any finite signed measure
`s : SignedMeasure ℝ` with zero mass, zero first moment, and finite second total-variation
moment — and for every threshold `H : ℝ` (with NO continuity or atomlessness hypothesis at `H`),

1. **Absolute convergence on `(0, ∞)`:**
   `IntegrableOn (fun t : ℝ => ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3) (Set.Ioi 0)`
2. **Exact compensated inversion formula:**
   `(∫ x : ℝ, signedQuadPayoff H x ∂μ) - (∫ x : ℝ, signedQuadPayoff H x ∂ν) = -(4 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3`.

The proof keeps `(t * (x - H) - sin(t * (x - H))) / t^3` intact during the Tonelli/Fubini
step on `ℝ × (0, ∞)` (justified by the exact `L^1` identity `(π / 4) ∫ (x - H)^2`), and
cancels the linear `t * (x - H)` term only inside the fixed-`t` spatial integral using equal
mass and equal first moment.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace BerryEsseen

/-! ## 1. Finite-measure moment and quadratic-payoff integrability helpers -/

/-- A finite Borel measure on `ℝ` with finite second moment has finite first moment. -/
theorem integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) :
    Integrable (fun x : ℝ => x) μ := by
  have hdom : Integrable (fun x : ℝ => (x ^ 2 + 1) / 2) μ :=
    (h2.add (integrable_const 1)).div_const 2
  refine hdom.mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg (|x| - 1)
  nlinarith [sq_abs x]

/-- Shifted second-moment integrability `Integrable (fun x => (x - H)^2) μ` from `Integrable (x^2) μ`
on any finite measure `μ`. -/
theorem integrable_sub_sq_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (H : ℝ) :
    Integrable (fun x : ℝ => (x - H) ^ 2) μ := by
  have h1 : Integrable (fun x : ℝ => x) μ := integrable_id_of_integrable_sq h2
  have hexp : (fun x : ℝ => (x - H) ^ 2) =
      fun x : ℝ => x ^ 2 - (2 * H) * x + H ^ 2 := by
    funext x; ring
  rw [hexp]
  exact (h2.sub (h1.const_mul (2 * H))).add (integrable_const (H ^ 2))

/-- Integrability of `signedQuadPayoff H` under finite second moment on any finite measure `μ`. -/
theorem integrable_signedQuadPayoff_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (H : ℝ) :
    Integrable (signedQuadPayoff H) μ := by
  refine (integrable_sub_sq_of_integrable_sq h2 H).mono'
    (continuous_signedQuadPayoff H).aestronglyMeasurable ?_
  filter_upwards with x
  unfold signedQuadPayoff
  rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq, sq_abs]

/-! ## 2. Single-measure Fubini exchange and fixed-`t` characteristic-function identity -/

/-- Shifted two-variable compensated sine kernel `K_H(x, t) = (t * (x - H) - sin(t * (x - H))) / t^3`. -/
def shiftedSineKernel (H : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.2 * (p.1 - H) - Real.sin (p.2 * (p.1 - H))) / p.2 ^ 3

/-- Product-measure integrability of `(x, t) ↦ (t * (x - H) - sin(t * (x - H))) / t^3`
on `μ ⊗ volume|_{(0, ∞)}` for any finite measure `μ` with finite second moment. -/
theorem integrable_prod_shiftedSineKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (H : ℝ) :
    Integrable (shiftedSineKernel H) (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : Measurable (shiftedSineKernel H) := by
    unfold shiftedSineKernel
    fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · exact Eventually.of_forall fun x => integrableOn_compensatedSineKernel (x - H)
  · refine ((integrable_sub_sq_of_integrable_sq h2 H).const_mul (Real.pi / 4)).congr ?_
    filter_upwards with x
    change (Real.pi / 4) * (x - H) ^ 2 =
      ∫ t in Ioi (0 : ℝ), ‖(t * (x - H) - Real.sin (t * (x - H))) / t ^ 3‖
    simp_rw [Real.norm_eq_abs]
    exact (integral_Ioi_abs_compensatedSineKernel (x - H)).symm

/-- Exact double-norm identity `∫_{(x, t)} |K_H(x, t)| d(μ ⊗ dt) = (π / 4) ∫ (x - H)^2 dμ`
licensing Fubini in Lemma `j:fourier:inversion` (`sections/fourier.tex`, lines 1749–1750). -/
theorem integral_prod_norm_shiftedSineKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (H : ℝ) :
    (∫ p : ℝ × ℝ, ‖shiftedSineKernel H p‖ ∂(μ.prod (volume.restrict (Ioi (0 : ℝ))))) =
      (Real.pi / 4) * ∫ x : ℝ, (x - H) ^ 2 ∂μ := by
  have hprod := (integrable_prod_shiftedSineKernel h2 H).norm
  rw [integral_prod _ hprod]
  have hinner : ∀ x : ℝ,
      (∫ t in Ioi (0 : ℝ), ‖shiftedSineKernel H (x, t)‖) = (Real.pi / 4) * (x - H) ^ 2 := by
    intro x
    unfold shiftedSineKernel
    simp_rw [Real.norm_eq_abs]
    exact integral_Ioi_abs_compensatedSineKernel (x - H)
  simp_rw [hinner, integral_const_mul]

/-- For a single finite measure `μ` with finite second moment, the spatial average of the
compensated sine kernel is integrable on `(0, ∞)`. -/
theorem integrableOn_spatial_compensatedSineKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (H : ℝ) :
    IntegrableOn
      (fun t : ℝ => ∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂μ)
      (Ioi 0) :=
  (integrable_prod_shiftedSineKernel h2 H).integral_prod_right

/-- Single-measure Fubini identity:
`∫_{t > 0} (∫_x (t(x - H) - sin(t(x - H))) / t^3 dμ) dt = (π / 4) ∫_x q_H(x) dμ`. -/
theorem integral_Ioi_spatial_compensatedSineKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (H : ℝ) :
    (∫ t in Ioi (0 : ℝ),
        ∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂μ) =
      (Real.pi / 4) * ∫ x : ℝ, signedQuadPayoff H x ∂μ := by
  have hprod := integrable_prod_shiftedSineKernel h2 H
  calc
    (∫ t in Ioi (0 : ℝ),
        ∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂μ)
        = ∫ p : ℝ × ℝ, shiftedSineKernel H p ∂(μ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
          (integral_prod_symm _ hprod).symm
    _ = ∫ x : ℝ, (∫ t in Ioi (0 : ℝ), shiftedSineKernel H (x, t)) ∂μ :=
          integral_prod _ hprod
    _ = ∫ x : ℝ, (Real.pi / 4) * signedQuadPayoff H x ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          unfold shiftedSineKernel signedQuadPayoff
          exact integral_Ioi_compensatedSineKernel (x - H)
    _ = (Real.pi / 4) * ∫ x : ℝ, signedQuadPayoff H x ∂μ := integral_const_mul _ _

/-- Imaginary part of the phase-shifted characteristic function:
`Im(e^{-i t H} charFun μ t) = ∫ x, sin(t * (x - H)) ∂μ` for every finite measure `μ`. -/
theorem im_cexp_mul_charFun_eq_integral_sin (μ : Measure ℝ) [IsFiniteMeasure μ] (H t : ℝ) :
    (Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * MeasureTheory.charFun μ t).im =
      ∫ x : ℝ, Real.sin (t * (x - H)) ∂μ := by
  rw [MeasureTheory.charFun_apply_real, ← integral_const_mul]
  have hcombine :
      (fun x : ℝ =>
        Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        fun x : ℝ => Complex.exp (((t * (x - H) : ℝ) : ℂ) * Complex.I) := by
    funext x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hcombine]
  have hint : Integrable
      (fun x : ℝ => Complex.exp (((t * (x - H) : ℝ) : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with x
    rw [Complex.norm_exp_ofReal_mul_I]
  have him := ContinuousLinearMap.integral_comp_comm Complex.imCLM hint
  simpa only [Complex.imCLM_apply, Function.comp_apply, Complex.exp_ofReal_mul_I_im] using him.symm

/-- Fixed-`t` spatial integral expansion for a single finite measure `μ` with finite first moment:
`∫ (t * (x - H) - sin(t * (x - H))) / t^3 ∂μ = (t * ∫ x ∂μ - t * H * μ.real univ - Im(e^{-i t H} charFun μ t)) / t^3`. -/
theorem spatial_compensatedSineKernel_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ) (H t : ℝ) :
    (∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂μ) =
      (t * (∫ x : ℝ, x ∂μ) - t * H * μ.real univ -
        (Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * MeasureTheory.charFun μ t).im) /
        t ^ 3 := by
  rw [integral_div, im_cexp_mul_charFun_eq_integral_sin]
  congr 1
  have hlin : Integrable (fun x : ℝ => t * (x - H)) μ := by
    have hrew : (fun x : ℝ => t * (x - H)) = fun x : ℝ => t * x - t * H := by
      funext x; ring
    rw [hrew]
    exact (h1.const_mul t).sub (integrable_const (t * H))
  have hsin : Integrable (fun x : ℝ => Real.sin (t * (x - H))) μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  rw [integral_sub hlin hsin]
  congr 1
  have hrew : (fun x : ℝ => t * (x - H)) = fun x : ℝ => t * x - t * H := by
    funext x; ring
  rw [hrew, integral_sub (h1.const_mul t) (integrable_const (t * H)),
    integral_const_mul, integral_const, smul_eq_mul]
  ring

/-! ## 3. Lemma `j:fourier:inversion` for pairs of finite positive measures -/

/-- Fixed-`t` cancellation of the linear compensation term for two finite measures `μ, ν` with
equal mass and equal first moment:
`(∫ K_H(x, t) ∂μ) - (∫ K_H(x, t) ∂ν) = -Im(e^{-i t H} (charFun μ t - charFun ν t)) / t^3`. -/
theorem spatial_compensatedSineKernel_sub_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ.real univ = ν.real univ)
    (h1μ : Integrable (fun x : ℝ => x) μ) (h1ν : Integrable (fun x : ℝ => x) ν)
    (hmean : (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂ν) (H t : ℝ) :
    (∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂μ) -
      (∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂ν) =
      -((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
          (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3 := by
  rw [spatial_compensatedSineKernel_eq h1μ H t, spatial_compensatedSineKernel_eq h1ν H t,
    hmass, hmean, mul_sub, Complex.sub_im]
  ring

/-- Absolute convergence (`IntegrableOn` on `(0, ∞)`) in Lemma `j:fourier:inversion`
for any pair of finite positive measures `μ, ν` with equal real mass, equal first moment,
and finite second moments. -/
theorem integrableOn_compensated_inversion_real {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ.real univ = ν.real univ)
    (h2μ : Integrable (fun x : ℝ => x ^ 2) μ)
    (h2ν : Integrable (fun x : ℝ => x ^ 2) ν)
    (hmean : (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂ν) (H : ℝ) :
    IntegrableOn
      (fun t : ℝ =>
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3)
      (Ioi 0) := by
  have hdiff := (integrableOn_spatial_compensatedSineKernel h2ν H).sub
    (integrableOn_spatial_compensatedSineKernel h2μ H)
  refine hdiff.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply]
  have h := spatial_compensatedSineKernel_sub_eq hmass
    (integrable_id_of_integrable_sq h2μ) (integrable_id_of_integrable_sq h2ν) hmean H t
  rw [neg_div] at h
  linarith

/-- Absolute convergence (`IntegrableOn` on `(0, ∞)`) in Lemma `j:fourier:inversion`
phrased with `μ Set.univ = ν Set.univ`. -/
theorem integrableOn_compensated_inversion {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ)
    (h2μ : Integrable (fun x : ℝ => x ^ 2) μ)
    (h2ν : Integrable (fun x : ℝ => x ^ 2) ν)
    (hmean : (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂ν) (H : ℝ) :
    IntegrableOn
      (fun t : ℝ =>
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3)
      (Ioi 0) :=
  integrableOn_compensated_inversion_real (by simp [Measure.real, hmass]) h2μ h2ν hmean H

/-- **Lemma `j:fourier:inversion` (positive-measure difference form, real mass hypothesis):**
for any finite positive Borel measures `μ, ν : Measure ℝ` with equal total mass, equal first
moment, and finite second moments, and every threshold `H : ℝ` (including atoms),
`∫ q_H dμ - ∫ q_H dν = -(4 / π) ∫_{t > 0} Im(e^{-i t H} (charFun μ t - charFun ν t)) / t^3 dt`. -/
theorem compensated_inversion_sub_real {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ.real univ = ν.real univ)
    (h2μ : Integrable (fun x : ℝ => x ^ 2) μ)
    (h2ν : Integrable (fun x : ℝ => x ^ 2) ν)
    (hmean : (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂ν) (H : ℝ) :
    (∫ x : ℝ, signedQuadPayoff H x ∂μ) - (∫ x : ℝ, signedQuadPayoff H x ∂ν) =
      -(4 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3 := by
  have hintμ := integrableOn_spatial_compensatedSineKernel h2μ H
  have hintν := integrableOn_spatial_compensatedSineKernel h2ν H
  have hsub_int :
      (∫ t in Ioi (0 : ℝ),
          ((∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂μ) -
            (∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂ν))) =
        (Real.pi / 4) *
          ((∫ x : ℝ, signedQuadPayoff H x ∂μ) - (∫ x : ℝ, signedQuadPayoff H x ∂ν)) := by
    rw [integral_sub hintμ hintν, integral_Ioi_spatial_compensatedSineKernel h2μ H,
      integral_Ioi_spatial_compensatedSineKernel h2ν H]
    ring
  have hcongr :
      (∫ t in Ioi (0 : ℝ),
          ((∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂μ) -
            (∫ x : ℝ, (t * (x - H) - Real.sin (t * (x - H))) / t ^ 3 ∂ν))) =
        -∫ t in Ioi (0 : ℝ),
          ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
              (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3 := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [spatial_compensatedSineKernel_sub_eq hmass
      (integrable_id_of_integrable_sq h2μ) (integrable_id_of_integrable_sq h2ν) hmean H t,
      neg_div]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have heq : (Real.pi / 4) *
      ((∫ x : ℝ, signedQuadPayoff H x ∂μ) - (∫ x : ℝ, signedQuadPayoff H x ∂ν)) =
      -∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3 :=
    hsub_int.symm.trans hcongr
  calc
    (∫ x : ℝ, signedQuadPayoff H x ∂μ) - (∫ x : ℝ, signedQuadPayoff H x ∂ν)
        = (4 / Real.pi) * ((Real.pi / 4) *
            ((∫ x : ℝ, signedQuadPayoff H x ∂μ) - (∫ x : ℝ, signedQuadPayoff H x ∂ν))) := by
              field_simp [hpi]
    _ = -(4 / Real.pi) * ∫ t in Ioi (0 : ℝ),
          ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
              (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3 := by
              rw [heq]
              ring

/-- **Lemma `j:fourier:inversion` (positive-measure difference form, `μ univ = ν univ`):**
exact compensated inversion formula for any pair of finite Borel measures `μ, ν : Measure ℝ`
with `μ Set.univ = ν Set.univ`, finite second moments, and equal first moments. -/
theorem compensated_inversion_sub {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ)
    (h2μ : Integrable (fun x : ℝ => x ^ 2) μ)
    (h2ν : Integrable (fun x : ℝ => x ^ 2) ν)
    (hmean : (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂ν) (H : ℝ) :
    (∫ x : ℝ, signedQuadPayoff H x ∂μ) - (∫ x : ℝ, signedQuadPayoff H x ∂ν) =
      -(4 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3 :=
  compensated_inversion_sub_real (by simp [Measure.real, hmass]) h2μ h2ν hmean H

/-! ## 4. General `SignedMeasure ℝ` formulation via Jordan decomposition -/

/-- Integral of a Banach-valued function against a finite signed measure `s : SignedMeasure ℝ`,
defined via its Jordan decomposition `s⁺ - s⁻`. -/
def signedMeasureIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : SignedMeasure ℝ) (f : ℝ → E) : E :=
  (∫ x, f x ∂s.toJordanDecomposition.posPart) -
    (∫ x, f x ∂s.toJordanDecomposition.negPart)

/-- Characteristic function `ŝ(t) = ∫ exp(i t x) ds(x)` of a finite signed measure `s : SignedMeasure ℝ`. -/
def signedMeasureCharFun (s : SignedMeasure ℝ) (t : ℝ) : ℂ :=
  MeasureTheory.charFun s.toJordanDecomposition.posPart t -
    MeasureTheory.charFun s.toJordanDecomposition.negPart t

/-- `signedMeasureCharFun s t` agrees with `signedMeasureIntegral s (fun x => exp(t * x * I))`. -/
theorem signedMeasureCharFun_eq_integral (s : SignedMeasure ℝ) (t : ℝ) :
    signedMeasureCharFun s t =
      signedMeasureIntegral s (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
  simp [signedMeasureCharFun, signedMeasureIntegral, MeasureTheory.charFun_apply_real]

/-- Absolute convergence (`IntegrableOn` on `(0, ∞)`) in Lemma `j:fourier:inversion`
for any finite signed measure `s : SignedMeasure ℝ` with mass `0`, first moment `0`,
and `∫ x^2 d|s|(x) < ∞` (`Integrable (fun x => x^2) s.totalVariation`). -/
theorem integrableOn_signedMeasure_compensated_inversion (s : SignedMeasure ℝ)
    (hmass : s univ = 0)
    (h2 : Integrable (fun x : ℝ => x ^ 2) s.totalVariation)
    (hmean : signedMeasureIntegral s (fun x : ℝ => x) = 0) (H : ℝ) :
    IntegrableOn
      (fun t : ℝ =>
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            signedMeasureCharFun s t).im) / t ^ 3)
      (Ioi 0) := by
  have h2_parts : Integrable (fun x : ℝ => x ^ 2) s.toJordanDecomposition.posPart ∧
      Integrable (fun x : ℝ => x ^ 2) s.toJordanDecomposition.negPart := by
    rwa [SignedMeasure.totalVariation, integrable_add_measure] at h2
  have hmass_eq :
      s.toJordanDecomposition.posPart.real univ =
        s.toJordanDecomposition.negPart.real univ := by
    have h := s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
    linarith
  have hmean_eq :
      (∫ x : ℝ, x ∂s.toJordanDecomposition.posPart) =
        ∫ x : ℝ, x ∂s.toJordanDecomposition.negPart :=
    sub_eq_zero.mp hmean
  exact integrableOn_compensated_inversion_real hmass_eq h2_parts.1 h2_parts.2 hmean_eq H

/-- **Lemma `j:fourier:inversion` (literal `SignedMeasure ℝ` statement, `sections/fourier.tex` lines 1734–1740):**
if a finite signed measure `s : SignedMeasure ℝ` has mass zero (`s univ = 0`), first moment zero,
and `Integrable (fun x => x^2) s.totalVariation`, then for every `H : ℝ`,
`∫ (x - H)|x - H| ds(x) = -(4 / π) ∫_{t > 0} Im(e^{-i t H} ŝ(t)) / t^3 dt`. -/
theorem signedMeasure_compensated_inversion (s : SignedMeasure ℝ)
    (hmass : s univ = 0)
    (h2 : Integrable (fun x : ℝ => x ^ 2) s.totalVariation)
    (hmean : signedMeasureIntegral s (fun x : ℝ => x) = 0) (H : ℝ) :
    signedMeasureIntegral s (signedQuadPayoff H) =
      -(4 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            signedMeasureCharFun s t).im) / t ^ 3 := by
  have h2_parts : Integrable (fun x : ℝ => x ^ 2) s.toJordanDecomposition.posPart ∧
      Integrable (fun x : ℝ => x ^ 2) s.toJordanDecomposition.negPart := by
    rwa [SignedMeasure.totalVariation, integrable_add_measure] at h2
  have hmass_eq :
      s.toJordanDecomposition.posPart.real univ =
        s.toJordanDecomposition.negPart.real univ := by
    have h := s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
    linarith
  have hmean_eq :
      (∫ x : ℝ, x ∂s.toJordanDecomposition.posPart) =
        ∫ x : ℝ, x ∂s.toJordanDecomposition.negPart :=
    sub_eq_zero.mp hmean
  exact compensated_inversion_sub_real hmass_eq h2_parts.1 h2_parts.2 hmean_eq H

end BerryEsseen
