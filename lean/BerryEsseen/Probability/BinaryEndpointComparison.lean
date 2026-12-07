module

public import BerryEsseen.Probability.BernoulliReference
public import BerryEsseen.Analysis.GaussianCdfBounds

/-! # A finite endpoint test for the full binomial Kolmogorov distance

The positive error of a closed binomial CDF decreases strictly between jumps.
For the opposite error, the left limit at a jump counts all observations below
that atom. Reflection converts this left limit to a closed endpoint of the
complementary Bernoulli law. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace BerryEsseen

/-- Positive, signed discrepancy immediately after the jump at count `k`. -/
def binaryRightError (p : ℝ) (n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k+1), bernoulliSumMass p n j) - gaussianCDF (bernoulliSumAtom p n k)

/-- Oppositely signed discrepancy immediately before the jump at count `k`. -/
def binaryLeftError (p : ℝ) (n k : ℕ) : ℝ :=
  gaussianCDF (bernoulliSumAtom p n k) - ∑ j ∈ Finset.range k, bernoulliSumMass p n j

/-- A finite maximum including the two exterior limits at counts zero and n. -/
def binaryEndpointMax (p : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n+1)).sup' (by simp) (fun k => max (binaryRightError p n k) (binaryLeftError p n k))

private theorem complement_mem {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 1-p ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [hp.2],by linarith [hp.1]⟩

theorem reflectedLaw_standardizedBernoulli (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    reflectedLaw (standardizedBernoulli p hp) = standardizedBernoulli (1-p) ⟨by linarith [hp.2],by linarith [hp.1]⟩ := by
  apply Subtype.ext
  change ((standardizedBernoulli p hp : Measure ℝ).map (fun x : ℝ => -x)) =
    (standardizedBernoulli (1-p) (complement_mem hp) : Measure ℝ)
  rw [standardizedBernoulli_coe,standardizedBernoulli_coe,
    Measure.map_add _ _ (by fun_prop)]
  have hm : Measurable (fun x : ℝ => -x) := by fun_prop
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm,
    sub_sub_cancel, neg_div, neg_neg]
  rw [mul_comm (1-p) p,add_comm]

theorem bernoulliSumAtom_complement (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    bernoulliSumAtom (1-p) n (n-k) = -bernoulliSumAtom p n k := by
  unfold bernoulliSumAtom
  rw [Nat.cast_sub hk,sub_sub_cancel,mul_comm (1-p) p]
  ring

theorem binaryLeftError_eq_complement_right (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    binaryLeftError p n k = binaryRightError (1-p) n (n-k) := by
  unfold binaryLeftError binaryRightError
  rw [← strictCDF_standardizedBernoulli_sum p hp n hn k hk,
      ← closedCDF_standardizedBernoulli_sum (1-p) (complement_mem hp) n hn (n-k) (Nat.sub_le ..),
      bernoulliSumAtom_complement p n k hk,← reflectedLaw_standardizedBernoulli p hp,
      closedCDF_reflectedSum_neg,gaussianCDF_neg]
  ring

theorem closedCDF_binary_at_threshold (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (x : ℝ) :
    closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x =
      ∑ k ∈ (Finset.range (n+1)).filter (fun j => bernoulliSumAtom p n j ≤ x),
        bernoulliSumMass p n k := by
  classical
  rw [closedCDF, normalizedSumLaw_standardizedBernoulli p hp n hn, Mixture.real_finset_sum]
  simp only [measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Set.indicator_apply,
    Pi.one_apply, Set.mem_Iic, bernoulliSumMass_eq_weight p hp]
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_filter]

/-- A positive discrepancy maximizer is an atom, even if the set of maximizers
is not a singleton. Below the first atom the error is negative; the last atom
always has positive error. -/
theorem exists_binary_right_endpoint (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∃ k ≤ n, x = bernoulliSumAtom p n k ∨
      closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x - gaussianCDF x <
        binaryRightError p n k := by
  classical
  let S := (Finset.range (n+1)).filter fun j => bernoulliSumAtom p n j ≤ x
  by_cases hS : S.Nonempty
  · let k := S.max' hS
    have hk : k ∈ S := Finset.max'_mem S hS
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_filter.mp hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk₁; omega
    refine ⟨k,hkn,?_⟩
    rcases le_iff_lt_or_eq.mp hk₂ with h | h
    · right
      have hEq : S = Finset.range (k+1) := by
        ext j
        constructor
        · intro hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
        · intro hj
          have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            ((bernoulliSumAtom_le_iff p hp n hn j k).mpr hjk).trans hk₂⟩
      rw [closedCDF_binary_at_threshold p hp n hn, ← show S =
        (Finset.range (n+1)).filter fun j => bernoulliSumAtom p n j ≤ x from rfl, hEq]
      exact sub_lt_sub_left (gaussianCDF_strictMono h) _
    · exact Or.inl h.symm
  · refine ⟨n,le_rfl,Or.inr ?_⟩
    rw [binaryRightError,sum_bernoulliSumMass,closedCDF_binary_at_threshold p hp n hn]
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (∑ j ∈ S, _) - _ < _
    rw [he, Finset.sum_empty]
    linarith only [gaussianCDF_pos x,gaussianCDF_lt_one (bernoulliSumAtom p n n)]

/-- Pointwise domination by a positive closed endpoint, retaining its count. -/
theorem exists_binary_right_endpoint_ge (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∃ k ≤ n, closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x - gaussianCDF x ≤
      binaryRightError p n k := by
  obtain ⟨k,hk,h|h⟩ := exists_binary_right_endpoint p hp n hn x
  · refine ⟨k,hk,?_⟩
    rw [h,closedCDF_standardizedBernoulli_sum p hp n hn k hk]
    exact le_rfl
  · exact ⟨k,hk,h.le⟩

/-- Continuity of the Gaussian reference lets the strict-CDF endpoint be
approached from below by genuine closed-CDF test points. -/
theorem strictCDF_negative_error_le_kolmogorovDistance (P : ProbabilityMeasure ℝ)
    (n : ℕ) (a : ℝ) :
    gaussianCDF a - (normalizedSumLaw P n).real (Iio a) ≤ kolmogorovDistance P n := by
  apply sub_le_iff_le_add.mpr
  apply le_of_tendsto ((hasDerivAt_gaussianCDF a).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio a)))
  filter_upwards [self_mem_nhdsWithin (a := a) (s := Iio a)] with x hx
  have hF : closedCDF (normalizedSumLaw P n) x ≤ (normalizedSumLaw P n).real (Iio a) :=
    measureReal_mono (Iic_subset_Iio.mpr hx)
  obtain ⟨h,_⟩ := abs_le.mp (cdfError_le_kolmogorovDistance P n x)
  linarith only [h,hF]

/-- Each signed jump and its opposite left limit must meet the prescribed
bound. Conversely these finitely many inequalities suffice at every real x. -/
theorem kolmogorovDistance_standardizedBernoulli_le_iff (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (B : ℝ) :
    kolmogorovDistance (standardizedBernoulli p hp) n ≤ B ↔
      ∀ k ≤ n, binaryRightError p n k ≤ B ∧ binaryLeftError p n k ≤ B := by
  constructor
  · intro h k hk
    constructor
    · unfold binaryRightError
      rw [← closedCDF_standardizedBernoulli_sum p hp n hn k hk]
      exact (le_abs_self _).trans ((cdfError_le_kolmogorovDistance _ n _).trans h)
    · unfold binaryLeftError
      rw [← strictCDF_standardizedBernoulli_sum p hp n hn k hk]
      exact (strictCDF_negative_error_le_kolmogorovDistance _ n _).trans h
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    apply cdfError_le_of_positive_bounds
    · obtain ⟨k,hk,hx⟩ := exists_binary_right_endpoint_ge p hp n hn x
      exact hx.trans (h k hk).1
    · rw [reflectedLaw_standardizedBernoulli]
      obtain ⟨j,hj,hx⟩ := exists_binary_right_endpoint_ge (1-p) (complement_mem hp) n hn (-x)
      have hcomp := binaryLeftError_eq_complement_right p hp n hn (n-j) (Nat.sub_le ..)
      rw [Nat.sub_sub_self hj] at hcomp
      exact hx.trans (hcomp ▸ (h (n-j) (Nat.sub_le ..)).2)

theorem kolmogorovDistance_standardizedBernoulli_eq_endpointMax (p : ℝ)
    (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (hn : 0 < n) :
    kolmogorovDistance (standardizedBernoulli p hp) n = binaryEndpointMax p n := by
  apply le_antisymm
  · apply (kolmogorovDistance_standardizedBernoulli_le_iff p hp n hn _).mpr
    intro k hk
    have h := Finset.le_sup' (fun j => max (binaryRightError p n j) (binaryLeftError p n j))
      (show k ∈ Finset.range (n+1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩
  · apply Finset.sup'_le
    intro k hk
    have h := (kolmogorovDistance_standardizedBernoulli_le_iff p hp n hn _).mp le_rfl k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact max_le h.1 h.2

end BerryEsseen
