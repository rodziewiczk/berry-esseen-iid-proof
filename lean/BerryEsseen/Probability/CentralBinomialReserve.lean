module

public import BerryEsseen.Analysis.CriticalStationaryBinomial
public import BerryEsseen.Analysis.OffCriticalStationaryBinomial
public import BerryEsseen.Probability.BinaryRawThreshold
public import BerryEsseen.Probability.PositiveReduction

/-! # A finite binomial reserve at central counts and raw thresholds

Outside the three Esseen probability rows the loss in the first-order coefficient
helps pay the expansion error. Across these rows the second-order term alone
pays it. At a raw threshold between two atoms the positive closed-event
score is largest at the left atom. Reflection controls the other sign at the
same threshold, including its jump.
-/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen

/-- A uniform reserve on the full central probability and count rectangle. -/
theorem central_binomial_atom_reserve_from_85000 {p : ℝ} (hp : p ∈ Icc (1/5:ℝ) (4/5))
    {n k : ℕ} (hn : 85000 ≤ n) (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 2) :
    binaryRightScore p n k < esseenConstant - (1/10000:ℝ)/n := by
  by_cases inner : p ∈ Icc (416/1000:ℝ) (422/1000)
  · exact threeRow_binomial_atom_reserve_from_85000 hn inner hδ
  have outside : p ≤ 416/1000 ∨ 422/1000 ≤ p := by
    by_contra! inside
    exact inner ⟨inside.1.le,inside.2.le⟩
  exact (offThreeRow_binomial_atom_full_reserve_from_85000 hp hn hδ outside).trans_le
    (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)) _)

/-- Left endpoints own the jumps of the positive closed CDF. This transfer
works with any bound uniform over central atoms at the given index. -/
private theorem raw_reserve_of_atom_reserve {p H T : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 15 ≤ n) (hH : |H| ≤ 2)
    (atom : ∀ k : ℕ, |(k:ℝ)-(n:ℝ)*p| ≤ 2 → binaryRightScore p n k < T) :
    Mixture.positiveCdfScore (standardizedBernoulli p ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)
      n (H/Real.sqrt (n:ℝ)) < T := by
  obtain ⟨k,hδ,hx⟩ := exists_central_atom_interval_of_bounded_raw_threshold hp (by omega : 5 ≤ n) hH
  have interior : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have nr : (15:ℝ) ≤ n := by exact_mod_cast hn
  have hk : k < n := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    linarith only [(abs_le.mp hδ).2,mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg n),nr]
  have h := positiveCdfScore_standardizedBernoulli_le_left_atom interior hk hx
  rw [positiveCdfScore_bernoulli_atom p interior n (by omega) k hk.le] at h
  exact h.trans_lt (atom k hδ)

/-- The reserve holds throughout every CDF step selected by a raw
threshold in the closed interval from −2 to 2. -/
theorem binary_raw_threshold_reserve_from_85000 {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 85000 ≤ n) (hH : |H| ≤ 2) :
    Mixture.positiveCdfScore (standardizedBernoulli p ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)
      n (H/Real.sqrt (n:ℝ)) < esseenConstant - (1/10000:ℝ)/n :=
  raw_reserve_of_atom_reserve hp (by omega) hH fun _ => central_binomial_atom_reserve_from_85000 hp hn

/-- The full 1/(500n) debit is available at every central atom from 100,000. -/
theorem central_binomial_atom_full_reserve_from_100000 {p : ℝ} (hp : p ∈ Icc (1/5:ℝ) (4/5))
    {n k : ℕ} (hn : 100000 ≤ n) (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 2) :
    binaryRightScore p n k < esseenConstant - (1/500:ℝ)/n := by
  by_cases inner : p ∈ Icc (416/1000:ℝ) (422/1000)
  · exact threeRow_binomial_atom_full_reserve_from_100000 hn inner hδ
  apply offThreeRow_binomial_atom_full_reserve_from_85000 hp (by omega) hδ
  by_contra! inside
  exact inner ⟨inside.1.le,inside.2.le⟩

/-- The quantitative binomial comparison at the original raw threshold. -/
theorem binary_raw_threshold_full_reserve_from_100000 {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 100000 ≤ n) (hH : |H| ≤ 2) :
    Mixture.positiveCdfScore (standardizedBernoulli p ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)
      n (H/Real.sqrt (n:ℝ)) < esseenConstant - (1/500:ℝ)/n :=
  raw_reserve_of_atom_reserve hp (by omega) hH fun _ => central_binomial_atom_full_reserve_from_100000 hp hn

/-- Reflection turns a negative signed error into a positive comparison at
`-H`. At a jump, the complement of the original closed event reflects to an
open lower tail, which is contained in the reflected closed lower tail. -/
private theorem absolute_raw_reserve_of_positive {p H T : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hH : |H| ≤ 2)
    (bound : ∀ {q G : ℝ} (hq : q ∈ Icc (1/5:ℝ) (4/5)), |G| ≤ 2 →
      Mixture.positiveCdfScore (standardizedBernoulli q ⟨by linarith only [hq.1], by linarith only [hq.2]⟩)
        n (G/Real.sqrt (n:ℝ)) < T) :
    let P := standardizedBernoulli p ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
    Real.sqrt (n:ℝ)/thirdAbsoluteMoment P * cdfError P n (H/Real.sqrt (n:ℝ)) < T := by
  have interior : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have comp : 1-p ∈ Icc (1/5:ℝ) (4/5) := ⟨by linarith only [hp.2],by linarith only [hp.1]⟩
  have two := absolute_point_score_le_max_positive (standardizedBernoulli p interior)
    (standardizedBernoulli_standardized p interior) n (H/Real.sqrt (n:ℝ))
  rw [reflectedLaw_standardizedBernoulli, ← neg_div] at two
  exact two.trans_lt (max_lt (bound hp hH) (bound comp (by simpa only [abs_neg] using hH : |-H| ≤ 2)))

/-- Absolute normalized CDF error at any raw threshold in `[-2,2]`, including
a threshold that coincides with an atom. -/
theorem binary_raw_threshold_absolute_reserve_from_85000 {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 85000 ≤ n) (hH : |H| ≤ 2) :
    let P := standardizedBernoulli p ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
    Real.sqrt (n:ℝ)/thirdAbsoluteMoment P * cdfError P n (H/Real.sqrt (n:ℝ)) <
      esseenConstant - (1/10000:ℝ)/n :=
  absolute_raw_reserve_of_positive hp hH fun hq hG => binary_raw_threshold_reserve_from_85000 hq hn hG

/-- Full `1/(500n)` reserve for the absolute normalized error throughout
the same raw-threshold interval from `100000` summands. -/
theorem binary_raw_threshold_absolute_full_reserve_from_100000 {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 100000 ≤ n) (hH : |H| ≤ 2) :
    let P := standardizedBernoulli p ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
    Real.sqrt (n:ℝ)/thirdAbsoluteMoment P * cdfError P n (H/Real.sqrt (n:ℝ)) <
      esseenConstant - (1/500:ℝ)/n :=
  absolute_raw_reserve_of_positive hp hH fun hq hG => binary_raw_threshold_full_reserve_from_100000 hq hn hG

theorem central_binomial_atom_reserve_from_400000 {p : ℝ} (hp : p ∈ Icc (1/5:ℝ) (4/5))
    {n k : ℕ} (hn : 400000 ≤ n) (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 2) :
    binaryRightScore p n k < esseenConstant - (1/10000:ℝ)/n :=
  central_binomial_atom_reserve_from_85000 hp (by omega) hδ

theorem binary_raw_threshold_reserve_from_400000 {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 400000 ≤ n) (hH : |H| ≤ 2) :
    Mixture.positiveCdfScore (standardizedBernoulli p ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)
      n (H/Real.sqrt (n:ℝ)) < esseenConstant - (1/10000:ℝ)/n :=
  binary_raw_threshold_reserve_from_85000 hp (by omega) hH

theorem central_binomial_atom_full_reserve_from_450000 {p : ℝ} (hp : p ∈ Icc (1/5:ℝ) (4/5))
    {n k : ℕ} (hn : 450000 ≤ n) (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 2) :
    binaryRightScore p n k < esseenConstant - (1/500:ℝ)/n :=
  central_binomial_atom_full_reserve_from_100000 hp (by omega) hδ

theorem binary_raw_threshold_full_reserve_from_450000 {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 450000 ≤ n) (hH : |H| ≤ 2) :
    Mixture.positiveCdfScore (standardizedBernoulli p ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)
      n (H/Real.sqrt (n:ℝ)) < esseenConstant - (1/500:ℝ)/n :=
  binary_raw_threshold_full_reserve_from_100000 hp (by omega) hH

theorem binary_raw_threshold_absolute_reserve_from_400000 {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 400000 ≤ n) (hH : |H| ≤ 2) :
    let P := standardizedBernoulli p ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
    Real.sqrt (n:ℝ)/thirdAbsoluteMoment P * cdfError P n (H/Real.sqrt (n:ℝ)) <
      esseenConstant - (1/10000:ℝ)/n :=
  binary_raw_threshold_absolute_reserve_from_85000 hp (by omega) hH

theorem binary_raw_threshold_absolute_full_reserve_from_450000 {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5:ℝ) (4/5)) (hn : 450000 ≤ n) (hH : |H| ≤ 2) :
    let P := standardizedBernoulli p ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
    Real.sqrt (n:ℝ)/thirdAbsoluteMoment P * cdfError P n (H/Real.sqrt (n:ℝ)) <
      esseenConstant - (1/500:ℝ)/n :=
  binary_raw_threshold_absolute_full_reserve_from_100000 hp (by omega) hH

end BerryEsseen
