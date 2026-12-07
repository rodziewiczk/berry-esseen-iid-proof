module

public import UniformTail.QuietScoreTransfer
public import UniformTail.QuietRange396
public import UniformTail.QuietRange700
public import BerryEsseen.Analysis.StationaryLowReserve
public import BerryEsseen.Analysis.StationaryExteriorWindow
public import BerryEsseen.Analysis.StationaryExteriorScore700

/-! The central probability strip has a signed stationary reserve. On
its two edges we use only the scalar endpoint score, evaluated at the
same integer count and with the sign of the displacement reversed. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen BerryEsseen.BinaryGrid Sharp.FixedIndex
namespace Sharp.UniformTail

private theorem score_on_band {n k : ℕ} (hn : 421 ≤ n) (top : n ≤ 2916) {p a b : ℝ}
    (mass : p ∈ Icc a b) (displacement : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (edge : (p ∈ Icc a (398/1000:ℝ) ∨ p ∈ Icc (436/1000:ℝ) b) →
      (n:ℝ)*p-k ∈ Icc (238/1000:ℝ) (445/1000) → binaryRightScore p n k ≤ 4097/10000) :
    binaryRightScore p n k ≤ esseenConstant := by
  by_cases central : p ∈ Icc (398/1000:ℝ) (436/1000)
  · have reserve := stationary_binomial_atom_reserve_421_through_2916 central hn top displacement
    exact reserve.le.trans (sub_le_self _ (by positivity))
  have side : p ∈ Icc a (398/1000:ℝ) ∨ p ∈ Icc (436/1000:ℝ) b := by
    by_cases left : p ≤ 398/1000
    · exact Or.inl ⟨mass.1,left⟩
    · exact Or.inr ⟨le_of_not_ge (fun h => central ⟨le_of_not_ge left,h⟩),mass.2⟩
  have bounded := edge side ⟨by linarith only [displacement.2],by linarith only [displacement.1]⟩
  linarith only [bounded,esseen_enclosure.1]

theorem quiet_excluded_421_to_624 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 421 ≤ n) (top : n ≤ 624) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) : False := by
  obtain ⟨prob,threshold⟩ := QuietWindow.rectangle396 roots same (by omega) f previous bad quiet
  apply quiet_excluded_by_score (by omega) f previous bad quiet prob threshold
  intro k displacement
  exact score_on_band hn (by omega) prob displacement (exterior_binomial_score_421_through_624 hn top)

theorem quiet_excluded_700_to_749 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 700 ≤ n) (top : n ≤ 749) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) : False := by
  obtain ⟨prob,threshold⟩ := QuietWindow.rectangle700 roots same hn f previous bad quiet
  apply quiet_excluded_by_score (by omega) f previous bad quiet
    ⟨by linarith only [prob.1],by linarith only [prob.2]⟩ threshold
  intro k displacement
  apply score_on_band (by omega) (by omega) prob displacement
  intro side phase
  exact exterior_binomial_score_700_through_749 hn top side
    ⟨by linarith only [phase.1],by linarith only [phase.2]⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_excluded_421_to_624
#print axioms Sharp.UniformTail.quiet_excluded_700_to_749
