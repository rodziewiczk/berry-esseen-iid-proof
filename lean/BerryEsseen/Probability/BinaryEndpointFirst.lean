module

public import BerryEsseen.Probability.BinaryEndpointLast
public import BerryEsseen.Probability.OneSummand
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # An all-index exclusion of the first count

Write q=1−p and z=√(np/q). The signed discrepancy at zero counts equals
q^n−Φ(−z). For n≥2, Bernoulli's inequality with real exponent n/2 gives
q^n≤(1+z²/2)⁻². On [0,2] we compare this decreasing envelope and the
Gaussian lower tail at opposite ends of 32 rational intervals. Beyond 2
the envelope alone suffices. The one-summand case is already proved for
every law. Together with the last-count exclusion, this leaves only the
strictly interior counts in a search for a sharp binary extremizer. -/

@[expose] public section
noncomputable section
open Set

namespace BerryEsseen

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
private theorem first_cells_checked : ∀ i : Fin 32,
    let l : ℚ := i.val/16
    let h : ℚ := (i.val+1)/16
    h * (1/(1+l^2/2)^2 - gaussianCDFRatLower 3 (-h)) ≤ (1/3 : ℚ) := by
  decide +kernel

private theorem first_profile_le {z : ℝ} (hz : 0 ≤ z) :
    z*(1/(1+z^2/2)^2-gaussianCDF (-z)) ≤ 1/3 := by
  have hden : 0 < (1+z^2/2)^2 := by positivity
  by_cases h : z < 2
  · let i := ⌊16*z⌋₊
    have hil : (i:ℝ) ≤ 16*z := Nat.floor_le (by positivity)
    have hih : 16*z < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have hi : i < 32 := by exact_mod_cast (show (i:ℝ) < 32 by linarith)
    let l := (i:ℚ)/16
    let t := ((i:ℚ)+1)/16
    have hl : (l:ℝ) ≤ z := by dsimp [l]; push_cast; linarith
    have ht : z ≤ (t:ℝ) := by dsimp [t]; push_cast; linarith
    have hn : 0 ≤ (l:ℝ) := by dsimp [l]; positivity
    have hs : (1+(l:ℝ)^2/2)^2 ≤ (1+z^2/2)^2 := by
      apply pow_le_pow_left₀ (by positivity) _ 2
      linarith only [pow_le_pow_left₀ hn hl 2]
    have hm := one_div_le_one_div_of_le (by positivity : 0 < (1+(l:ℝ)^2/2)^2) hs
    have hg := (gaussianCDFRatLower_le 3 (-t)).trans (gaussianCDF_mono (show (((-t):ℚ):ℝ) ≤ -z by push_cast; exact neg_le_neg ht))
    have hv := sub_le_sub hm hg
    have hc := (Rat.cast_le (K := ℝ)).mpr (first_cells_checked ⟨i,hi⟩)
    change ((t*(1/(1+l^2/2)^2-gaussianCDFRatLower 3 (-t)):ℚ):ℝ) ≤ _ at hc
    push_cast at hc
    rcases le_or_gt 0 (1/(1+z^2/2)^2-gaussianCDF (-z)) with hp | hp
    · exact (mul_le_mul ht hv hp (hz.trans ht)).trans hc
    · exact (mul_nonpos_of_nonneg_of_nonpos hz hp.le).trans (by norm_num)
  · have hz2 : 2 ≤ z := le_of_not_gt h
    have hq : 2*z ≤ z^2 := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz2)]
    have hpow : 0 ≤ (z^2/2-z)*(z^2/2+z) := mul_nonneg (by linarith) (by positivity)
    have hx : z*(1/(1+z^2/2)^2) ≤ 1/3 := by
      rw [mul_one_div,div_le_iff₀ hden]
      nlinarith only [hpow,hq,hz2]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (gaussianCDF_nonneg _)) hz).trans hx

private theorem first_binomial_envelope {n : ℕ} (hn : 2 ≤ n) {p q z : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q = 1) (hz : z^2 = n*p/q) :
    q^n ≤ 1/(1+z^2/2)^2 := by
  let s := p/q
  have hs : 0 ≤ s := (div_pos hp hq).le
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hB := one_add_mul_self_le_rpow_one_add (show -1 ≤ s by linarith) (show 1 ≤ (n:ℝ)/2 by linarith)
  have hB2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(n:ℝ)/2*s) hB 2
  rw [← Real.rpow_mul_natCast (by positivity),show (n:ℝ)/2*(2:ℕ) = (n:ℝ) by push_cast; ring,
    Real.rpow_natCast] at hB2
  have h1 : 1+s = 1/q := by dsimp only [s]; field_simp; linarith
  have h2 : (n:ℝ)/2*s = z^2/2 := by rw [hz]; dsimp [s]; ring
  rw [h1,h2,one_div_pow] at hB2
  exact (le_div_iff₀ (by positivity)).mpr (by
    have := (le_div_iff₀ (pow_pos hq n)).mp hB2
    linarith only [this])

/-- Across all probabilities and all positive sample sizes the first closed
jump stays strictly below 11/27. -/
theorem binaryRightScore_first_lt {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    binaryRightScore p n 0 < 11/27 := by
  by_cases hn1 : n = 1
  · subst n
    have hP := standardizedBernoulli_standardized p hp
    have hb := ((normalizedScore_standardizedBernoulli_le_iff p hp 1 (by decide) _).mp
      hP.normalizedScore_one_le_two_fifths 0 (by decide)).1
    exact hb.trans_lt (by norm_num)
  let q := 1-p
  let z := Real.sqrt (n*p/q)
  have hq : 0 < q := sub_pos.mpr hp.2
  have hv : 0 < p*q := mul_pos hp.1 hq
  have hn' := Nat.cast_pos (α := ℝ).mpr hn
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hsq : z^2 = n*p/q := Real.sq_sqrt (div_nonneg (mul_nonneg hn'.le hp.1.le) hq.le)
  have hmul : z^2*q = n*p := (eq_div_iff hq.ne').mp hsq
  have hr : Real.sqrt ((n:ℝ)*(p*q)) = q*z := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hq.le hz)).mp
    rw [Real.sq_sqrt (by positivity)]
    linear_combination -q*hmul
  have hatom : bernoulliSumAtom p n 0 = -z := by
    change (((0:ℕ):ℝ)-n*p)/Real.sqrt ((n:ℝ)*(p*q)) = -z
    rw [div_eq_iff (Real.sqrt_pos.mpr (mul_pos hn' hv)).ne',hr]
    push_cast; linarith only [hmul]
  have hd := one_sub_two_mul_self_sub_pos p
  have hf : q/(1-2*p*(1-p)) < 11/9 := by
    rw [div_lt_iff₀ hd]; dsimp [q]; nlinarith [sq_nonneg (44*p-13)]
  have hf0 := div_nonneg hq.le hd.le
  have hscale : Real.sqrt n / rhoB p = (q/(1-2*p*(1-p)))*z := by
    rw [rhoB,div_div_eq_mul_div,← Real.sqrt_mul (Nat.cast_nonneg n),hr]; ring
  have hmass := first_binomial_envelope (by omega : 2 ≤ n) hp.1 hq (by dsimp [q]; ring) hsq
  have herr := (mul_le_mul_of_nonneg_left (sub_le_sub_right hmass (gaussianCDF (-z))) hz).trans
    (first_profile_le hz)
  rw [binaryRightScore,binaryRightError,hscale,hatom,Finset.sum_range_one]
  simp only [bernoulliSumMass,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero,Nat.sub_zero]
  change (q/(1-2*p*(1-p)))*z*(q^n-gaussianCDF (-z)) < _
  rw [mul_assoc]
  calc
    _ ≤ (q/(1-2*p*(1-p)))*(1/3) := mul_le_mul_of_nonneg_left herr hf0
    _ < (11/9:ℝ)*(1/3) := mul_lt_mul_of_pos_right hf (by norm_num)
    _ = 11/27 := by norm_num

/-- Above the exterior-count reserve it suffices to check the strictly interior
stationary counts, in the strict form required for a finite-index comparison. -/
theorem uniform_binary_strict_bound_iff_interior_counts (n : ℕ) (hn : 0 < n)
    {T : ℝ} (hT : 11/27 ≤ T) :
    (∀ p : ℝ, ∀ hp : p ∈ Ioo (0:ℝ) 1, normalizedScore (standardizedBernoulli p hp) n < T) ↔
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ k < n, 0 < k → 0 < binaryRightScore p n k →
      binaryParameterSlope n k (k+1) 1 (binaryRightScore p n k) p = 0 → binaryRightScore p n k < T := by
  rw [uniform_binary_strict_bound_iff_counts_below_last n hn hT]
  constructor
  · intro h p hp k hk _; exact h p hp k hk
  · intro h p hp k hk hpos hs
    rcases k.eq_zero_or_pos with rfl | hk0
    · exact (binaryRightScore_first_lt hn hp).trans_le hT
    · exact h p hp k hk hk0 hpos hs

/-- If an actual Bernoulli law attains the unrestricted positive-score
supremum at level at least 11/27, its threshold is an interior jump and its
probability is stationary at that same unrestricted level. -/
theorem exists_interior_count_of_bernoulli_positive_max {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hmax : Mixture.positiveCdfScore (standardizedBernoulli p hp) n x = optimalConstant n)
    (hC : 11/27 ≤ optimalConstant n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ x = bernoulliSumAtom p n k ∧
      binaryRightScore p n k = optimalConstant n ∧
      binaryParameterSlope n k (k+1) 1 (optimalConstant n) p = 0 := by
  obtain ⟨k,hk,hx,_⟩ := exists_count_of_bernoulli_positive_max p hp n hn x hmax
  rw [hx,positiveCdfScore_bernoulli_atom p hp n hn k hk] at hmax
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (not_lt_of_ge (hC.trans hmax.ge)) (binaryRightScore_first_lt hn hp)
  have hkn : k ≠ n := by
    rintro rfl
    exact (not_lt_of_ge (hC.trans hmax.ge)) (binaryRightScore_last_lt hn hp)
  refine ⟨k,Nat.pos_of_ne_zero hk0,lt_of_le_of_ne hk hkn,hx,hmax,?_⟩
  rw [← hmax]
  apply binaryParameterSlope_eq_zero_of_maximal_score hp hn hk
  intro q hq
  have hb := normalizedScore_le_optimalConstant (standardizedBernoulli_standardized q hq) n
  exact (((normalizedScore_standardizedBernoulli_le_iff q hq n hn _).mp hb k hk).1).trans hmax.ge

end BerryEsseen
