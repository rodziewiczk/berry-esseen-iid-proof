module
public import UniformTail.OuterMeshWindow
public import UniformTail.OuterMeshBounds
public import UniformTail.QuietFiniteSigned

/-! A central Bernoulli contact uses the signed inner mesh. A contact in
either outer strip uses its two certified endpoints and the chord bound. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

theorem quiet_excluded_51_to_274 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 51 ≤ n) (top : n ≤ 274) (tested : outerRow n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (previous : optimalConstant (n-1) ≤ esseenConstant)
    (bad : esseenConstant < optimalConstant n) (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) : False := by
  let p : ℝ := P (Ioi 0)
  obtain ⟨prob,threshold,centralThreshold⟩ := QuietWindow.finite_location roots same hn f previous bad quiet
  by_cases central : p ∈ Icc (38/100:ℝ) (47/100)
  · exact quiet_central_mesh_excluded (by omega) (by omega) f bad quiet central (centralThreshold central)
  obtain ⟨k,_,inside,jump,score,_⟩ := quiet_contact (by omega) f bad quiet
  have hp := f.law.real_positive_weight_mem_Ioo
  have scale : Real.sqrt (p*(1-p)) ≤ 1/2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith only [sq_nonneg (p-1/2)])
  have near : |(k:ℝ)-(n:ℝ)*p| ≤ 1 := by
    rw [jump_displacement (p:=p) (by omega) hp jump,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (2:ℝ)*(1/2) := mul_le_mul threshold scale (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have bound := outerRow_score hn top inside.le tested prob central near
  change binaryRightScore p n k = optimalConstant n at score
  change binaryRightScore p n k ≤ 4097/10000 at bound
  linarith only [score,bound,bad,esseen_enclosure.1]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_excluded_51_to_274
