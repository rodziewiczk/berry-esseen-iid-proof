module

public import BerryEsseen.Analysis.ScalarNormalizations

/-! # Exact integer prefixes for a binomial probability cell

At a rational probability a/d the first m binomial masses share denominator
d^n. The evaluator adds their integer numerators. Rounding this sum upward in
units of 2⁻²⁰ and using monotonicity in p gives the bound on the whole cell. -/

@[expose] public section
open Set

namespace BerryEsseen.BinaryGrid

/-- Numerator of one binomial mass on the grid with common denominator d^n.
The factorial quotient avoids computing binomial coefficients by Pascal recursion
when reducing an actual certificate in Lean's kernel. -/
def binaryMassNum (n a d j : ℕ) : ℕ :=
  Nat.fast_choose n j * a^j * (d-a)^(n-j)

/-- Exact prefix numerator with the first m counts included. -/
def binaryPrefixNum (n a d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => binaryPrefixNum n a d m + binaryMassNum n a d m

/-- Upper integer for the CDF times 2²⁰, with the final unit covering the
remainder of Euclidean division. -/
def binaryCdfGridUpper (n a d m : ℕ) : ℕ :=
  binaryPrefixNum n a d m * 1048576 / d^n + 1

theorem binaryMassNum_exact {n a d j : ℕ} (hj : j ≤ n) (hd : 0 < d) (ha : a ≤ d) :
    (binaryMassNum n a d j : ℝ) / (d:ℝ)^n = bernoulliSumMass ((a:ℝ)/d) n j := by
  have hd' : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hsub : 1-(a:ℝ)/d = ((d:ℝ)-a)/d := by field_simp
  have hpow : (d:ℝ)^n = (d:ℝ)^j*(d:ℝ)^(n-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
  unfold binaryMassNum bernoulliSumMass
  rw [← Nat.choose_eq_fast_choose,hsub,div_pow,div_pow]
  push_cast [Nat.cast_sub ha]
  rw [hpow]
  ring

theorem binaryPrefixNum_exact {n a d m : ℕ} (hm : m ≤ n+1) (hd : 0 < d) (ha : a ≤ d) :
    (binaryPrefixNum n a d m : ℝ) / (d:ℝ)^n =
      ∑ j ∈ Finset.range m, bernoulliSumMass ((a:ℝ)/d) n j := by
  induction m with
  | zero => simp [binaryPrefixNum]
  | succ j ih =>
    rw [binaryPrefixNum,Nat.cast_add,add_div,Finset.sum_range_succ,ih (by omega),
      binaryMassNum_exact (by omega) hd ha]

private theorem scaled_prefix_lt_upper {n a d m : ℕ} (hd : 0 < d) :
    (1048576:ℝ) * ((binaryPrefixNum n a d m:ℝ)/(d:ℝ)^n) < (binaryCdfGridUpper n a d m:ℝ) := by
  have h := Nat.lt_mul_div_succ (binaryPrefixNum n a d m * 1048576) (pow_pos hd n)
  change _ < d^n * binaryCdfGridUpper n a d m at h
  have hr : (binaryPrefixNum n a d m:ℝ)*1048576 < (d:ℝ)^n * (binaryCdfGridUpper n a d m:ℝ) := by
    exact_mod_cast h
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hd) n)]
  simpa only [mul_comm] using hr

/-- Upper bound for every probability to the right of the cell's left endpoint,
including the degenerate probabilities 0 and 1. -/
theorem binaryCdfGridUpper_sound {n k a d : ℕ} (hk : k ≤ n) (hd : 0 < d) (ha : a ≤ d)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hl : (a:ℝ) ≤ (d:ℝ)*p) :
    (1048576:ℝ)*(∑ j ∈ Finset.range (k+1), bernoulliSumMass p n j) ≤
      (binaryCdfGridUpper n a d (k+1):ℝ) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have har : (a:ℝ)/d ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hd'.le,
      (div_le_iff₀ hd').mpr (by simpa only [one_mul] using (Nat.cast_le.mpr ha : (a:ℝ) ≤ d))⟩
  have hmono := sum_bernoulliSumMass_antitoneOn n k har hp
    ((div_le_iff₀ hd').mpr (by simpa [mul_comm] using hl))
  refine (mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℝ) ≤ 1048576)).trans ?_
  dsimp only
  rw [← binaryPrefixNum_exact (m := k+1) (Nat.succ_le_succ hk) hd ha]
  exact (scaled_prefix_lt_upper hd).le

end BerryEsseen.BinaryGrid
