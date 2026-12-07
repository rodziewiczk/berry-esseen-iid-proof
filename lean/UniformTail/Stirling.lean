module

public import Sharp.BinomialMass
public import BerryEsseen.Analysis.BinomialStirlingBounds

/-! The factorial remainder in the binomial mass at an interior count.
This estimate has no asymptotic threshold. Multiplying the log remainder
by n leaves a quantity bounded solely by the empirical variance. -/

@[expose] public section
noncomputable section
open BerryEsseen
namespace Sharp.UniformTail

def logCorrection (n k : ℕ) : ℝ :=
  stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder (n-k)

private theorem remainder_antitone {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    stirlingLogRemainder n ≤ stirlingLogRemainder k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [stirlingLogRemainder_eq_log_stirlingSeq (by omega),
    stirlingLogRemainder_eq_log_stirlingSeq (by omega)]
  exact sub_le_sub_right (Stirling.log_stirlingSeq'_antitone (show i ≤ j by omega)) _

/-- Robbins' estimates for the three factorials give a one-sided correction.
The variance here is that of a Bernoulli variable with probability k/n. -/
theorem correction_bounds {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    let r := (k:ℝ)/n
    0 ≤ -(n:ℝ)*logCorrection n k ∧ -(n:ℝ)*logCorrection n k ≤ 1/(12*(r*(1-r))) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have M : (0:ℝ) < (n-k:ℕ) := Nat.cast_pos.mpr (by omega)
  have hm := stirlingLogRemainder_nonneg (by omega : 0 < n-k)
  have plus := stirlingLogRemainder_nonneg (by omega : 0 < n)
  have upper : -logCorrection n k ≤ 1/(12*(k:ℝ)) + 1/(12*((n-k:ℕ):ℝ)) := by
    unfold logCorrection
    linarith only [plus, stirlingLogRemainder_le hk, stirlingLogRemainder_le (by omega : 0 < n-k)]
  constructor
  · have s : logCorrection n k ≤ 0 := by
      unfold logCorrection
      linarith only [remainder_antitone hk hkn.le,hm]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn.le) s
  · calc
      -(n:ℝ)*logCorrection n k = (n:ℝ)*(-logCorrection n k) := by ring
      _ ≤ (n:ℝ)*(1/(12*(k:ℝ)) + 1/(12*((n-k:ℕ):ℝ))) :=
        mul_le_mul_of_nonneg_left upper hn.le
      _ = _ := by
        rw [show 1-(k:ℝ)/n = ((n-k:ℕ):ℝ)/n by rw [Nat.cast_sub hkn.le]; field_simp]
        field_simp
        rw [Nat.cast_sub hkn.le]
        ring

end Sharp.UniformTail
#print axioms Sharp.UniformTail.correction_bounds
