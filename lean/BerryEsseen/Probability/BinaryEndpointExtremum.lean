module

public import BerryEsseen.Analysis.BinaryParameterCalculus
public import BerryEsseen.Probability.BinaryEndpointScore

/-! # Interior attainment and stationarity for the binary family

A fixed count gives a continuous normalized score even at degenerate Bernoulli
parameters. The normalized jump error vanishes there because its discrepancy is
bounded by one and its moment factor tends to zero. Compactness in the parameter
and finiteness of the count therefore give an actual positive, interior
maximizer. Differentiating the excess at the maximizing level yields an exact
one-dimensional equation for the remaining candidates. -/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace BerryEsseen

private theorem abs_rightError_le_one {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (n k : ℕ) (hk : k ≤ n) : |binaryRightError p n k| ≤ 1 := by
  have h0 := bernoulliSumMass_nonneg_of_mem_Icc hp n
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
    (fun j _ _ => h0 j)
  rw [sum_bernoulliSumMass] at hle
  have hge := Finset.sum_nonneg (s := Finset.range (k+1)) (fun j _ => h0 j)
  have hlo := gaussianCDF_pos (bernoulliSumAtom p n k)
  have hhi := gaussianCDF_lt_one (bernoulliSumAtom p n k)
  unfold binaryRightError
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem continuous_binary_scale (n : ℕ) :
    Continuous (fun p : ℝ => Real.sqrt n / rhoB p) := by
  simp_rw [rhoB,div_div_eq_mul_div]
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact ne_of_gt (by nlinarith [sq_nonneg (x-1/2)])

@[simp] theorem binaryRightScore_zero (n k : ℕ) : binaryRightScore 0 n k = 0 := by
  simp [binaryRightScore,rhoB]

@[simp] theorem binaryRightScore_one (n k : ℕ) : binaryRightScore 1 n k = 0 := by
  simp [binaryRightScore,rhoB]

/-- The vanishing moment factor controls the Gaussian term even at a degenerate
parameter where the standardized atom itself need not have a finite limit. -/
theorem continuousOn_binaryRightScore (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    ContinuousOn (fun p => binaryRightScore p n k) (Icc (0:ℝ) 1) := by
  intro p hp
  by_cases hi : p ∈ Ioo (0:ℝ) 1
  · have hF := (hasDerivAt_binaryPrefix hn (Nat.succ_le_succ hk) p).continuousAt
    have hG := (hasDerivAt_gaussianCDF _).continuousAt.comp
      (hasDerivAt_bernoulliSumAtom hn k hi).continuousAt
    exact ((continuous_binary_scale n).continuousAt.mul (hF.sub hG)).continuousWithinAt
  · have he : p = 0 ∨ p = 1 := by
      rcases lt_or_eq_of_le hp.1 with hl | hl
      · exact Or.inr (le_antisymm hp.2 (le_of_not_gt fun hu => hi ⟨hl,hu⟩))
      · exact Or.inl hl.symm
    have hz : binaryRightScore p n k = 0 := by rcases he with rfl|rfl <;> simp
    have hs : Real.sqrt n / rhoB p = 0 := by rcases he with rfl|rfl <;> simp [rhoB]
    change Tendsto _ _ (𝓝 (binaryRightScore p n k))
    rw [hz]
    apply squeeze_zero_norm' (a := fun x => Real.sqrt n / rhoB x)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hscale : 0 ≤ Real.sqrt n / rhoB x := by
        rw [rhoB,div_div_eq_mul_div]
        exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by nlinarith [sq_nonneg (x-1/2)])
      rw [Real.norm_eq_abs,binaryRightScore,abs_mul,abs_of_nonneg hscale]
      simpa using mul_le_mul_of_nonneg_left (abs_rightError_le_one hx n k hk) hscale
    · rw [← hs]
      exact (continuous_binary_scale n).continuousWithinAt

private theorem exists_maximal_binary_count (n : ℕ) (hn : 0 < n) :
    ∃ p ∈ Ioo (0:ℝ) 1, ∃ k ≤ n, 0 < binaryRightScore p n k ∧
      ∀ q ∈ Icc (0:ℝ) 1, ∀ j ≤ n, binaryRightScore q n j ≤ binaryRightScore p n k := by
  classical
  have every (k : Fin (n+1)) := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩)
    (continuousOn_binaryRightScore n hn k (by omega))
  choose q hmem hq using every
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => binaryRightScore (q k) n k.val)
    Finset.univ_nonempty
  have hmax (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (j : ℕ) (hj : j ≤ n) :
      binaryRightScore t n j ≤ binaryRightScore (q i) n i := by
    let a : Fin (n+1) := ⟨j,by omega⟩
    exact (isMaxOn_iff.mp (hq a) t ht).trans (hi a (Finset.mem_univ _))
  have hpos : 0 < binaryRightScore (q i) n i := by
    apply lt_of_lt_of_le _ (hmax (1/2) (by constructor <;> norm_num) n le_rfl)
    rw [binaryRightScore,binaryRightError,sum_bernoulliSumMass]
    exact mul_pos (div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
      (rhoB_pos_of_mem_Ioo (by constructor <;> norm_num))) (sub_pos.mpr (gaussianCDF_lt_one _))
  have hopen : q i ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hmem i
    constructor
    · exact lt_of_le_of_ne hl (fun he => by simp [← he] at hpos)
    · exact lt_of_le_of_ne hu (fun he => by simp [he] at hpos)
  exact ⟨q i,hopen,i,by omega,hpos,hmax⟩

/-- Factoring the excess keeps the same threshold while varying the probability. -/
theorem binaryParameterExcess_eq_score_sub_mul_rho {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (n k : ℕ) (T : ℝ) :
    binaryParameterExcess n k (k+1) 1 T p = (binaryRightScore p n k - T) * rhoB p := by
  unfold binaryParameterExcess binaryRightScore binaryRightError
  field_simp [(rhoB_pos_of_mem_Ioo hp).ne']

/-- At an interior maximum of a count's score, the excess at that same level
has derivative zero. Its displayed slope consists of binomial masses, the
Gaussian density and the derivative of the third absolute moment. -/
theorem binaryParameterSlope_eq_zero_of_maximal_score {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hmax : ∀ q ∈ Ioo (0:ℝ) 1, binaryRightScore q n k ≤ binaryRightScore p n k) :
    binaryParameterSlope n k (k+1) 1 (binaryRightScore p n k) p = 0 := by
  let T := binaryRightScore p n k
  have he : IsMaxOn (binaryParameterExcess n k (k+1) 1 T) (Ioo 0 1) p := by
    apply isMaxOn_iff.mpr
    intro q hq
    rw [binaryParameterExcess_eq_score_sub_mul_rho hq,binaryParameterExcess_eq_score_sub_mul_rho hp]
    change _ ≤ (T-T)*rhoB p
    rw [sub_self,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax q hq)) (rhoB_pos_of_mem_Ioo hq).le
  exact (he.isLocalMax (isOpen_Ioo.mem_nhds hp)).hasDerivAt_eq_zero
    (hasDerivAt_binaryParameterExcess hn (Nat.succ_le_succ hk) k 1 T hp).1

/-- At every positive sample size the best score over all standardized
Bernoulli laws and thresholds is attained by an interior parameter and a
specific closed count. The same point satisfies the exact parameter equation. -/
theorem exists_bernoulli_optimizer (n : ℕ) (hn : 0 < n) :
    ∃ p : ℝ, ∃ hp : p ∈ Ioo (0:ℝ) 1, ∃ k ≤ n,
      0 < binaryRightScore p n k ∧
      normalizedScore (standardizedBernoulli p hp) n = binaryRightScore p n k ∧
      (∀ q : ℝ, ∀ hq : q ∈ Ioo (0:ℝ) 1,
        normalizedScore (standardizedBernoulli q hq) n ≤ binaryRightScore p n k) ∧
      binaryParameterSlope n k (k+1) 1 (binaryRightScore p n k) p = 0 := by
  obtain ⟨p,hp,k,hk,hpos,hmax⟩ := exists_maximal_binary_count n hn
  have hb := (uniform_binary_bound_iff_positive_endpoints n hn (binaryRightScore p n k)).mpr
    (fun q hq j hj => hmax q ⟨hq.1.le,hq.2.le⟩ j hj)
  have hle := ((normalizedScore_standardizedBernoulli_le_iff p hp n hn _).mp le_rfl k hk).1
  exact ⟨p,hp,k,hk,hpos,(hb p hp).antisymm hle,hb,
    binaryParameterSlope_eq_zero_of_maximal_score hp hn hk (fun q hq => hmax q ⟨hq.1.le,hq.2.le⟩ k hk)⟩

/-- A uniform bound can equivalently be tested only at the stationary positive
endpoints. The critical-point equation is explicit, with no derivatives left
as hypotheses for the checker. -/
theorem uniform_binary_bound_iff_stationary_endpoints (n : ℕ) (hn : 0 < n) (T : ℝ) :
    (∀ p : ℝ, ∀ hp : p ∈ Ioo (0:ℝ) 1, normalizedScore (standardizedBernoulli p hp) n ≤ T) ↔
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ k ≤ n, 0 < binaryRightScore p n k →
      binaryParameterSlope n k (k+1) 1 (binaryRightScore p n k) p = 0 → binaryRightScore p n k ≤ T := by
  constructor
  · intro h p hp k hk _ _
    exact (uniform_binary_bound_iff_positive_endpoints n hn T).mp h p hp k hk
  · intro h p hp
    obtain ⟨q,hq,k,hk,hpos,_,hbest,hslope⟩ := exists_bernoulli_optimizer n hn
    exact (hbest p hp).trans (h q hq k hk hpos hslope)


/-- Strict comparisons suffice as well: at fixed sample size compact
attainment rules out a sequence of strict scores approaching the target
without a critical point at that level. -/
theorem uniform_binary_strict_bound_iff_stationary_endpoints (n : ℕ) (hn : 0 < n) (T : ℝ) :
    (∀ p : ℝ, ∀ hp : p ∈ Ioo (0:ℝ) 1, normalizedScore (standardizedBernoulli p hp) n < T) ↔
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ k ≤ n, 0 < binaryRightScore p n k →
      binaryParameterSlope n k (k+1) 1 (binaryRightScore p n k) p = 0 → binaryRightScore p n k < T := by
  constructor
  · intro h p hp k hk _ _
    exact (((normalizedScore_standardizedBernoulli_le_iff p hp n hn _).mp le_rfl k hk).1).trans_lt (h p hp)
  · intro h p hp
    obtain ⟨q,hq,k,hk,hpos,_,hbest,hslope⟩ := exists_bernoulli_optimizer n hn
    exact (hbest p hp).trans_lt (h q hq k hk hpos hslope)

end BerryEsseen
