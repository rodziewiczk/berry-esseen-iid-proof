module
public import UniformTail.QuietRange275
public import UniformTail.QuietFloorTransfer
public import BerryEsseen.Analysis.SignedBinomialReserve
public import BerryEsseen.Certificates.SignedBinomialLowerStrips
public import BerryEsseen.Certificates.SignedBinomialStrips

/-! Any actual contact with central sign probability and short raw
threshold has its jump in the signed endpoint mesh. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen BerryEsseen.BinaryGrid Sharp.FixedIndex
namespace Sharp.UniformTail

theorem quiet_central_mesh_excluded {n : ℕ} (hn : 47 ≤ n) (top : n ≤ 328)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0)
    (mass : (P (Ioi 0):ℝ) ∈ Icc (38/100:ℝ) (47/100)) (threshold : |H| ≤ 63/50) : False := by
  let p : ℝ := P (Ioi 0)
  obtain ⟨k,_,inside,jump,score,_⟩ := quiet_contact (by omega) f bad quiet
  have broad := jump_displacement_le (p:=p) (by omega) f.law.real_positive_weight_mem_Ioo jump threshold
  have phase : (n:ℝ)*p-k ∈ Icc (-(63/100):ℝ) (63/100) :=
    ⟨by linarith only [(abs_le.mp broad).2],by linarith only [(abs_le.mp broad).1]⟩
  have reserve : binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
    by_cases low : n ≤ 195
    · exact SignedMesh.reserve_of_coarse_strip hn low inside.le (SignedMesh.lower_strips_verified hn low) mass phase
    · exact SignedMesh.reserve_of_strip hn top inside.le (SignedMesh.strips_verified (by omega) top) mass phase
  have nonneg : 0 ≤ (1/500:ℝ)/n := by positivity
  change binaryRightScore p n k = optimalConstant n at score
  linarith only [score,bad,reserve,nonneg]

theorem quiet_excluded_275_to_328 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 275 ≤ n) (top : n ≤ 328) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) : False := by
  obtain ⟨mass,h⟩ := QuietWindow.rectangle275 roots same hn f previous bad quiet
  exact quiet_central_mesh_excluded (by omega) top f bad quiet
    ⟨by linarith only [mass.1],by linarith only [mass.2]⟩ h

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_excluded_275_to_328
