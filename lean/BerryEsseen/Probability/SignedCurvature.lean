module

public import BerryEsseen.Probability.UnlicensedRemainderBounds

/-!
# Curvature before the sign license, retaining a signed third-moment bound

Only the universal density interval `[0, 2/5]` is used. A lower bound on the
actual signed third moment improves the curvature without assuming a positive
density floor or a central support gap. Positivity of the resulting curvature
remains a separate numerical condition.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- Lower curvature using a signed lower bound on gamma. -/
def signedCellCurvature (gammaLower c rho : ℝ) : ℝ :=
  c * rho + min 0 gammaLower / 5

/-- The negative part of the gamma bound is priced at the density ceiling;
its positive part can only be priced at zero before a density floor is known. -/
theorem min_gamma_density_lower {gammaLower gamma phi : ℝ}
    (hg : gammaLower ≤ gamma) (hp : 0 ≤ phi) (hpu : phi ≤ 2 / 5) :
    min 0 gammaLower / 5 ≤ gamma * phi / 2 := by
  have hm : min 0 gammaLower ≤ gamma := (min_le_right _ _).trans hg
  have hprod := mul_le_mul_of_nonneg_right hm hp
  have hneg := mul_le_mul_of_nonpos_left hpu (min_le_left 0 gammaLower)
  nlinarith

/-- Actual conservation curvature, with no gap, gamma-sign or density-floor
assumption. The bound is valid even at n=0; conservation itself uses n>0. -/
theorem conservation_curvature_lower_of_gamma_ge
    (P : ProbabilityMeasure ℝ) (n : ℕ) (H c : ℝ) {gammaLower : ℝ}
    (hg : gammaLower ≤ thirdSignedMoment P) :
    signedCellCurvature gammaLower c (thirdAbsoluteMoment P) ≤
      c * thirdAbsoluteMoment P + thirdSignedMoment P *
        gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2 := by
  have hphi := (gaussianPDFReal_bounds_of_abs_le
    (le_refl |H / Real.sqrt (n : ℝ)|)).2.trans certConstPhi0_upper.le
  have h := min_gamma_density_lower hg
    (gaussianPDFReal_nonneg 0 1 (H / Real.sqrt (n : ℝ))) hphi
  unfold signedCellCurvature
  linarith

/-- The lower-left corner licenses the whole nonnegative c/rho rectangle. -/
theorem signedCellCurvature_pos_of_lower_corner
    {g c₀ c r₀ r : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c)
    (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r)
    (hQ : 0 < signedCellCurvature g c₀ r₀) :
    0 < signedCellCurvature g c r := by
  have hprod : c₀ * r₀ ≤ c * r :=
    mul_le_mul hc hr hr₀ (hc₀.trans hc)
  unfold signedCellCurvature at *
  linarith

/-- Whenever the signed gamma input improves on -rho, this improves on the
earlier universal curvature `(c-1/5)*rho`. -/
theorem unlicensedCurvature_le_signedCellCurvature
    {g c r : ℝ} (hr : 0 ≤ r) (hg : -r ≤ g) :
    (c - 1 / 5) * r ≤ signedCellCurvature g c r := by
  have hmin : -r ≤ min 0 g := le_min (by linarith) hg
  unfold signedCellCurvature
  linarith

/-- A nonnegative gamma lower bound leaves the full c*rho curvature. -/
theorem signedCellCurvature_of_nonneg {g : ℝ} (hg : 0 ≤ g) (c r : ℝ) :
    signedCellCurvature g c r = c * r := by
  simp [signedCellCurvature, min_eq_left hg]

end BerryEsseen
