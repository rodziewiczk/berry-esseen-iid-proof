module

public import Sharp.Phase
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The numerical moment polynomial is the integral of the very same majorant. -/

public section
noncomputable section
open MeasureTheory
namespace Sharp.Phase

theorem centered_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : Quartic ℝ) (y : ℝ) (X : Ω → ℝ)
    (hX : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → Integrable (fun ω => X ω ^ j) μ)
    (hmean : ∫ ω, X ω ∂μ = 0) :
    Integrable (fun ω => p.eval (y + X ω)) μ ∧
    (∫ ω, p.eval (y + X ω) ∂μ) =
      momentCost p y (∫ ω, X ω^2 ∂μ) (∫ ω, X ω^3 ∂μ) (∫ ω, X ω^4 ∂μ) := by
  let a := p.c₁ + 2*p.c₂*y + 3*p.c₃*y^2 + 4*p.c₄*y^3
  let b := p.c₂ + 3*p.c₃*y + 6*p.c₄*y^2
  let d := p.c₃ + 4*p.c₄*y
  have expansion : (fun ω => p.eval (y + X ω)) =
      (fun ω => p.eval y + a*X ω + b*X ω^2 + d*X ω^3 + p.c₄*X ω^4) := by
    funext ω; dsimp [Quartic.eval, a, b, d]; ring
  have h₀ := integrable_const (μ := μ) (p.eval y)
  have h₁ : Integrable X μ := by simpa using hX 1 (by decide) (by decide)
  have h₂ := (hX 2 (by decide) (by decide)).const_mul b
  have h₃ := (hX 3 (by decide) (by decide)).const_mul d
  have h₄ := (hX 4 (by decide) (by decide)).const_mul p.c₄
  have hlinear : Integrable (fun ω => p.eval y + a*X ω) μ := h₀.add (h₁.const_mul a)
  have hquadratic : Integrable (fun ω => p.eval y + a*X ω + b*X ω^2) μ := hlinear.add h₂
  have hcubic : Integrable (fun ω => p.eval y + a*X ω + b*X ω^2 + d*X ω^3) μ := hquadratic.add h₃
  rw [expansion]
  refine ⟨hcubic.add h₄, ?_⟩
  rw [integral_add hcubic h₄, integral_add hquadratic h₃, integral_add hlinear h₂,
    integral_add h₀ (h₁.const_mul a)]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    hmean, mul_zero, add_zero, momentCost, b, d]
  ring

end Sharp.Phase
