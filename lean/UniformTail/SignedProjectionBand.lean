module

public import UniformTail.RootProjection
public import Sharp.MomentCover

/-! Fourteen closed skewness intervals cover a signed moment band. Given
a law in the band, select an interval containing its actual third signed
moment. Empty projection results are impossible, and a live result keeps
the scaled defect paid at the floor. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.ConservationBudget Sharp.FixedIndex
namespace Sharp.UniformTail

def rootCell (rho beta gamma : RationalRange) (i : Fin 14) : MomentCell :=
  ⟨rho, beta, gamma.fourteenth i⟩

theorem signed_band_projection {rho beta gamma : RationalRange} {ceiling : ℚ}
    {w : Fin 14 → RootProjection}
    (checked : ∀ i, (w i).check (rootCell rho beta gamma i) ceiling)
    {n : ℕ} (hn : 19 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) (upper : optimalConstant n ≤ (ceiling:ℝ))
    (absThird : rho.Contains (thirdAbsoluteMoment P)) (second : beta.Contains (signedSecondMoment P))
    (third : gamma.Contains (thirdSignedMoment P)) :
    ∃ (i : Fin 14) (row : ProjectedRow), (w i).result = .live row ∧
      (rootCell rho beta gamma i).Contains P ∧ row.Contains P H ∧
      (n:ℝ) * supportGapDefect P ≤ 19 * (row.bounds.defect:ℝ) := by
  obtain ⟨i, skew⟩ := RationalRange.exists_fourteenth third
  have moments : (rootCell rho beta gamma i).Contains P := ⟨absThird,second,skew⟩
  have projected := RootProjection.sound (checked i) hn f bad moments upper
  cases eq : (w i).result with
  | empty => rw [eq] at projected; exact False.elim projected
  | live row =>
    rw [eq] at projected
    exact ⟨i,row,eq,moments,projected⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.signed_band_projection
