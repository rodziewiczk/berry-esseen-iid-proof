module
public import UniformTail.OuterMeshRows

public section
open Real Set BerryEsseen BerryEsseen.BinaryGrid
namespace Sharp.UniformTail

theorem outerRow_score {n k : ℕ} (hn : 51 ≤ n) (top : n ≤ 274) (hk : k ≤ n)
    (test : outerRow n) {p : ℝ} (mass : p ∈ Icc ((outerLow n:ℝ)/10000) ((outerHigh n:ℝ)/10000))
    (edge : p ∉ Icc (38/100:ℝ) (47/100)) (phase : |(k:ℝ)-(n:ℝ)*p| ≤ 1) :
    binaryRightScore p n k ≤ 4097/10000 := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
  have limits : 2500 ≤ outerLow n ∧ outerLow n < 3800 ∧ 4700 ≤ outerHigh n ∧ outerHigh n ≤ 5500 := by
    by_cases high : 170 ≤ n <;> by_cases mid : 100 ≤ n <;> norm_num [outerLow,outerHigh,high,mid]
  by_cases side : p ≤ 38/100
  · have endpt : outerLow n+(3800-outerLow n) = 3800 := by omega
    apply outerStrip_sound hn top hk limits.1 (by omega) (by omega) left _ phase
    rw [endpt]
    exact ⟨mass.1,by norm_num; linarith only [side]⟩
  have high : 47/100 < p := lt_of_not_ge (fun h => edge ⟨(lt_of_not_ge side).le,h⟩)
  have size : 4700 < outerHigh n := by
    by_contra! h
    have cap : (outerHigh n:ℝ) ≤ 4700 := by exact_mod_cast h
    linarith only [cap,mass.2,high]
  have tested := (Bool.or_eq_true_iff.mp right).resolve_left (by simp [Nat.ne_of_gt size])
  have endpt : 4700+(outerHigh n-4700)=outerHigh n := by omega
  apply outerStrip_sound hn top hk (by decide : 2500 ≤ 4700) (by omega) (by omega) tested _ phase
  rw [endpt]
  exact ⟨by norm_num; linarith only [high],mass.2⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.outerRow_score
