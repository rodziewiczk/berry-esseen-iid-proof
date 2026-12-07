module

public import BerryEsseen.Analysis.ContactCalculus
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# From contact to compact support

This module isolates the deterministic support argument. A nonpositive,
integrable contact expression of integral zero vanishes almost everywhere.
Upper semicontinuity extends that equality to the topological support. Its
negative cubic term then excludes both tails, since the event term is bounded.
No fourth moment or a priori bounded-support hypothesis is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BerryEsseen

/-- Upper semicontinuity is the direction needed here: the nonnegative
superlevel set is closed, so an almost-everywhere equality extends to support. -/
theorem eq_zero_on_support_of_nonpos
    (μ : Measure ℝ) {f : ℝ → ℝ} (hf : UpperSemicontinuous f)
    (hi : Integrable f μ) (hn : ∀ x, f x ≤ 0) (hz : ∫ x, f x ∂μ = 0) :
    ∀ x ∈ μ.support, f x = 0 := by
  have hneg : (fun x => -f x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => neg_nonneg.mpr (hn x)) hi.neg).mp
      (by simp only [integral_neg, hz, neg_zero])
  have hae : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hneg] with x hx
    simp only [Pi.zero_apply, neg_eq_zero] at hx
    exact hx.ge
  have hs := μ.support_subset_of_isClosed (hf.isClosed_preimage 0) hae
  intro x hx
  exact le_antisymm (hn x) (hs hx)

/-- A bounded event term and a quadratic polynomial are dominated by a
strictly negative cubic. The radius is explicit and depends only on the
displayed coefficients, not on any continuity of the event function. -/
theorem cubic_penalty_negative_outside
    (a b d e c : ℝ) (hc : 0 < c) (h : ℝ → ℝ)
    (hh : ∀ y, |h y| ≤ 1) {y : ℝ}
    (hy : 1 + (|a| + |b| + |d| + |e|) / c < |y|) :
    a * h y + b * y + d * y ^ 2 + e - c * |y| ^ 3 < 0 := by
  let M := |a| + |b| + |d| + |e|
  have hM : 0 ≤ M := by positivity
  have hr : 1 < |y| := lt_of_le_of_lt
    (le_add_of_nonneg_right (div_nonneg hM hc.le)) hy
  have hr0 : 0 < |y| := lt_trans zero_lt_one hr
  have hr2 : 0 < |y| ^ 2 := pow_pos hr0 _
  have hrle : |y| ≤ |y| ^ 2 := by nlinarith [sq_nonneg (|y| - 1)]
  have h1r2 : 1 ≤ |y| ^ 2 := le_trans hr.le hrle
  have ha : a * h y ≤ |a| * |y| ^ 2 := calc
    a * h y ≤ |a * h y| := le_abs_self _
    _ = |a| * |h y| := abs_mul _ _
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (hh y) (abs_nonneg _)
    _ ≤ |a| * |y| ^ 2 := mul_le_mul_of_nonneg_left h1r2 (abs_nonneg _)
  have hb : b * y ≤ |b| * |y| ^ 2 := calc
    b * y ≤ |b * y| := le_abs_self _
    _ = |b| * |y| := abs_mul _ _
    _ ≤ |b| * |y| ^ 2 := mul_le_mul_of_nonneg_left hrle (abs_nonneg _)
  have hd : d * y ^ 2 ≤ |d| * |y| ^ 2 := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg y)
  have he : e ≤ |e| * |y| ^ 2 := calc
    e ≤ |e| := le_abs_self _
    _ ≤ |e| * |y| ^ 2 := by nlinarith [abs_nonneg e]
  have hMr : M < c * |y| := by
    have hm : M / c < |y| := by dsimp [M] at *; linarith
    exact (div_lt_iff₀ hc).mp hm |>.trans_eq (mul_comm _ _)
  have hdom := mul_lt_mul_of_pos_right hMr hr2
  dsimp [M] at hdom
  nlinarith [ha, hb, hd, he]

theorem upperSemicontinuous_contactExpression (n : ℕ) (H c rho beta F : ℝ)
    {h : ℝ → ℝ} (hh : UpperSemicontinuous h) :
    UpperSemicontinuous (fun y => contactExpression n H c rho beta F (h y) y) := by
  have hk : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
  have hterm : UpperSemicontinuous (fun y =>
      (n : ℝ) * Real.sqrt (n : ℝ) * (h y - F)) :=
    (show Continuous (fun z : ℝ => (n : ℝ) * Real.sqrt (n : ℝ) * (z - F)) by
      fun_prop).comp_upperSemicontinuous hh
        (fun _ _ hz => mul_le_mul_of_nonneg_left (sub_le_sub_right hz F) hk)
  have hp : Continuous (fun y : ℝ =>
      (n : ℝ) * y * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
      (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * rho) / 2 *
        (y ^ 2 - 1) - c * (|y| ^ 3 - rho - 3 * y * beta)) := by fun_prop
  convert hterm.add hp.upperSemicontinuous using 1
  funext y
  unfold contactExpression
  ring

/-- The negative cubic excludes both tails of every bounded replacement
probability. No assumption on the sign of the raw threshold is needed. -/
theorem contactExpression_negative_outside (n : ℕ) (H c rho beta F : ℝ)
    (hc : 0 < c) (h : ℝ → ℝ) (hh : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ R : ℝ, ∀ y : ℝ, R < |y| → contactExpression n H c rho beta F (h y) y < 0 := by
  let a : ℝ := (n : ℝ) * Real.sqrt (n : ℝ)
  let b : ℝ := (n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * beta
  let d : ℝ := (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * rho) / 2
  let e : ℝ := -a * F - d + c * rho
  refine ⟨1 + (|a| + |b| + |d| + |e|) / c, ?_⟩
  intro y hy
  have hb : ∀ z, |h z| ≤ 1 := fun z => by rw [abs_of_nonneg (hh z).1]; exact (hh z).2
  have hn := cubic_penalty_negative_outside a b d e c hc h hb hy
  convert hn using 1
  dsimp [contactExpression, a, b, d, e]
  ring

/-- Contact plus its zero integral forces equality everywhere on support. -/
theorem contactExpression_eq_zero_on_support (μ : Measure ℝ)
    (n : ℕ) (H c rho beta F : ℝ) (h : ℝ → ℝ)
    (hh : UpperSemicontinuous h)
    (hi : Integrable (fun y => contactExpression n H c rho beta F (h y) y) μ)
    (hn : ∀ y, contactExpression n H c rho beta F (h y) y ≤ 0)
    (hz : ∫ y, contactExpression n H c rho beta F (h y) y ∂μ = 0) :
    ∀ y ∈ μ.support, contactExpression n H c rho beta F (h y) y = 0 :=
  eq_zero_on_support_of_nonpos μ
    (upperSemicontinuous_contactExpression n H c rho beta F hh) hi hn hz

/-- Compactness is a conclusion of the contact argument. Positivity of the
cubic coefficient and the bounded event probability supply the missing tail
bound, after the support equality has been established. -/
theorem isCompact_support_of_contactExpression (μ : Measure ℝ)
    (n : ℕ) (H c rho beta F : ℝ) (hc : 0 < c) (h : ℝ → ℝ)
    (hh : UpperSemicontinuous h) (hb : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1)
    (hi : Integrable (fun y => contactExpression n H c rho beta F (h y) y) μ)
    (hn : ∀ y, contactExpression n H c rho beta F (h y) y ≤ 0)
    (hz : ∫ y, contactExpression n H c rho beta F (h y) y ∂μ = 0) :
    IsCompact μ.support := by
  have heq := contactExpression_eq_zero_on_support μ n H c rho beta F h hh hi hn hz
  obtain ⟨R, hR⟩ := contactExpression_negative_outside n H c rho beta F hc h hb
  apply isCompact_Icc.of_isClosed_subset μ.isClosed_support
  intro y hy
  have hle : |y| ≤ R := le_of_not_gt (fun hr => by
    have := hR y hr
    rw [heq y hy] at this
    exact lt_irrefl (0 : ℝ) this)
  exact abs_le.mp hle

end BerryEsseen
