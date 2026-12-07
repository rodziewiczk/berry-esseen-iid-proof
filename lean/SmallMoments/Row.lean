module

public import SmallMoments.Conditioning

/-! A certificate row pays for the same cubic on every interval. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

/-- An upper bound for a linear term on a closed interval. -/
def endpoint (a lo hi : ℝ) : ℝ := max (a*lo) (a*hi)

private theorem mul_le_endpoint {a lo hi y : ℝ} (hy : y ∈ Set.Icc lo hi) :
    a*y ≤ endpoint a lo hi := by
  rcases le_total 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_left hy.2 ha).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hy.1 ha).trans (le_max_left _ _)

/-- The four stored coefficients. The interval-dependent part of their cost
is taken only after their expectation under the common law is evaluated. -/
structure Coefficients where
  linear : ℝ
  quadratic : ℝ
  signedCube : ℝ
  absoluteCube : ℝ

def Coefficients.value (a : Coefficients) (x : ℝ) : ℝ :=
  a.linear*x + a.quadratic*x^2 + a.signedCube*x^3 + a.absoluteCube*|x|^3

def Coefficients.cost (a : Coefficients) (g₀ g₁ r₀ r₁ : ℝ) : ℝ :=
  a.quadratic + endpoint a.signedCube g₀ g₁ + endpoint a.absoluteCube r₀ r₁

theorem of_ae_price {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {g₀ g₁ r₀ r₁ : ℝ}
    (hg : (∫ x : ℝ, x^3 ∂(P : Measure ℝ)) ∈ Set.Icc g₀ g₁)
    (hr : thirdAbsoluteMoment P ∈ Set.Icc r₀ r₁)
    (a : Coefficients) {m : ℕ} {t c u : ℝ}
    (h : ∀ᵐ x ∂(P : Measure ℝ), chargedCDF P c m (t-x) - (a.value x + c*|x|^3)
      + a.cost g₀ g₁ r₀ r₁ ≤ u) : chargedCDF P c (m+1) t ≤ u := by
  let e := a.cost g₀ g₁ r₀ r₁
  apply (cubic_majorant_ae P hP c m t (u-e)
    a.linear a.quadratic a.signedCube a.absoluteCube ?_).trans
  · have hs := mul_le_endpoint (a := a.signedCube) hg
    have hu := mul_le_endpoint (a := a.absoluteCube) hr
    dsimp [e, Coefficients.cost]
    linarith
  · filter_upwards [h] with x hp
    dsimp [Coefficients.value] at hp
    dsimp [e]
    linarith

end Sharp.SmallMoments
