module

public import BerryEsseen.Probability.BinaryEndpointComparison

/-! # Positive endpoint scores and the binary subproblem

For fixed n and p, multiplying the two jump discrepancies by the common
scale gives the normalized Kolmogorov score. When p varies over (0,1),
its reflection also belongs to that family, so positive closed endpoints
alone suffice to test a uniform target. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open BerryEsseen.Mixture

namespace BerryEsseen

/-- The normalized positive discrepancy at a specified count. -/
def binaryRightScore (p : ℝ) (n k : ℕ) : ℝ :=
  Real.sqrt (n:ℝ)/rhoB p * binaryRightError p n k

theorem positiveCdfScore_bernoulli_atom (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    positiveCdfScore (standardizedBernoulli p hp) n (bernoulliSumAtom p n k) =
      binaryRightScore p n k := by
  rw [positiveCdfScore,closedCDF_standardizedBernoulli_sum p hp n hn k hk,
    thirdAbsoluteMoment_standardizedBernoulli]
  rfl

theorem normalizedScore_standardizedBernoulli_eq_endpointMax (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) :
    normalizedScore (standardizedBernoulli p hp) n = Real.sqrt (n:ℝ)/rhoB p * binaryEndpointMax p n := by
  rw [normalizedScore,thirdAbsoluteMoment_standardizedBernoulli,
    kolmogorovDistance_standardizedBernoulli_eq_endpointMax p hp n hn]
  ring

theorem normalizedScore_standardizedBernoulli_le_iff (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (T : ℝ) :
    normalizedScore (standardizedBernoulli p hp) n ≤ T ↔
      ∀ k ≤ n, binaryRightScore p n k ≤ T ∧ binaryRightScore (1-p) n (n-k) ≤ T := by
  have hs : 0 < Real.sqrt (n:ℝ)/rhoB p :=
    div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (rhoB_pos_of_mem_Ioo hp)
  have hq : rhoB (1-p) = rhoB p := by
    unfold rhoB
    rw [sub_sub_cancel,mul_comm (1-p) p]
    ring
  have he : normalizedScore (standardizedBernoulli p hp) n =
      kolmogorovDistance (standardizedBernoulli p hp) n * (Real.sqrt (n:ℝ)/rhoB p) := by
    rw [normalizedScore,thirdAbsoluteMoment_standardizedBernoulli]; ring
  rw [he,← le_div_iff₀ hs,kolmogorovDistance_standardizedBernoulli_le_iff p hp n hn]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [binaryLeftError_eq_complement_right p hp n hn k hk,le_div_iff₀ hs,le_div_iff₀ hs,
    binaryRightScore,binaryRightScore,hq]
  rw [mul_comm (binaryRightError p n k),mul_comm (binaryRightError (1-p) n (n-k))]

/-- Reflection absorbs the left limits when all Bernoulli parameters are tested. -/
theorem uniform_binary_bound_iff_positive_endpoints (n : ℕ) (hn : 0 < n) (T : ℝ) :
    (∀ p : ℝ, ∀ hp : p ∈ Ioo (0:ℝ) 1, normalizedScore (standardizedBernoulli p hp) n ≤ T) ↔
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ k ≤ n, binaryRightScore p n k ≤ T := by
  constructor
  · intro h p hp k hk
    exact ((normalizedScore_standardizedBernoulli_le_iff p hp n hn T).mp (h p hp) k hk).1
  · intro h p hp
    apply (normalizedScore_standardizedBernoulli_le_iff p hp n hn T).mpr
    intro k hk
    exact ⟨h p hp k hk,h (1-p) ⟨by linarith [hp.2],by linarith [hp.1]⟩ (n-k) (Nat.sub_le ..)⟩

/-- A Bernoulli law attaining the all-law positive-score supremum can do so only
exactly at a count atom. The same count dominates all other positive atoms. -/
theorem exists_count_of_bernoulli_positive_max (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (x : ℝ)
    (hmax : positiveCdfScore (standardizedBernoulli p hp) n x = optimalConstant n) :
    ∃ k ≤ n, x = bernoulliSumAtom p n k ∧
      ∀ j ≤ n, binaryRightScore p n j ≤ binaryRightScore p n k := by
  have hP := standardizedBernoulli_standardized p hp
  have hatom (j : ℕ) (hj : j ≤ n) : binaryRightScore p n j ≤ optimalConstant n := by
    rw [← positiveCdfScore_bernoulli_atom p hp n hn j hj]
    exact (positiveCdfScore_le_normalizedScore _ hP n _).trans (normalizedScore_le_optimalConstant hP n)
  obtain ⟨k,hk,h|h⟩ := exists_binary_right_endpoint p hp n hn x
  · rw [h,positiveCdfScore_bernoulli_atom p hp n hn k hk] at hmax
    exact ⟨k,hk,h,fun j hj => (hatom j hj).trans hmax.ge⟩
  · have hs := mul_lt_mul_of_pos_left h (div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
        (rhoB_pos_of_mem_Ioo hp))
    rw [positiveCdfScore,thirdAbsoluteMoment_standardizedBernoulli] at hmax
    change _ < binaryRightScore p n k at hs
    rw [hmax] at hs
    exact ((not_lt_of_ge (hatom k hk)) hs).elim

end BerryEsseen
