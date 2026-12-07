module

public import integration.FourierTaylor
public import integration.FourierMomentPrices

/-! Specialize the Taylor expansion to one certificate cell and the
four-fifths cutoff. The coefficients and amplitude here can be evaluated
with rational arithmetic before integrating the power remainder. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.LowFrequency

theorem cell_taylor {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {R M lo hi : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Set.Icc (lo:ℝ) hi) (rad : hi < R)
    {u : ℝ} (hu : u ∈ Set.Icc 0 (cutoff:ℝ)) :
    let a := fourthPrice M lo
    let z := fifthPrice R M lo hi
    let E := taylorError R M hi
    let B := leadingNorm a z+cutoff^2*E
    |fourierCoeffA P| ≤ (a:ℝ) ∧ |fourierCoeffZ P| ≤ (z:ℝ) ∧
      ‖charTaylorRem6 P u‖ ≤ (E:ℝ)*u^6 ∧
      ‖marginalCharFun P u-cubicGaussianCharFun P u‖ ≤ (B:ℝ)*u^4 := by
  intro a z E B
  obtain ⟨ac,zc⟩ := coefficients law supp four lo₀ skew rad
  have six := sixth_moment law supp four
  have h6 := integrable_sixth_of_ae_abs_le supp
  have root := RationalRoot.brackets (x:=a^2+cutoff^2*z^2) (by positivity)
  have r₀ : (0:ℝ) ≤ leadingNorm a z := by exact_mod_cast root.2.2.1.le
  have r₂ : (a:ℝ)^2+(cutoff:ℝ)^2*(z:ℝ)^2 ≤ (leadingNorm a z:ℝ)^2 := by
    exact_mod_cast root.2.2.2.le
  have value : (E:ℝ) = errorPrice (sixthPrice R M) hi cutoff := by
    dsimp only [E,taylorError,errorPrice]; push_cast; rfl
  refine ⟨ac,zc,?_,?_⟩
  · rw [value]; exact taylor_sixth law h6 skew.2 six hu
  · have hb := amplitude law h6 skew.2 six ac zc r₀ r₂ hu
    dsimp only [B]; push_cast; rw [value]; exact hb

end Sharp.LowFrequency
