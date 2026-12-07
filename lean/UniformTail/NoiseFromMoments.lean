module

public import integration.StripTriangle
public import integration.ClusterCut

/-! A truly two-point marginal satisfies β = 1 − 2p. A moment and
probability cell disjoint from this line has strictly positive noise at
every positive sample size. No estimate for a binomial cdf is required. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.IidCounts Sharp.ClusterSide
namespace Sharp.UniformTail

def apartFromBinary (mass beta : RationalRange) : Bool :=
  decide (beta.hi < 1-2*mass.hi ∨ 1-2*mass.lo < beta.lo)

theorem positive_noise {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {mass beta : RationalRange} (pband : mass.Contains ((P:Measure ℝ).real (Ioi 0)))
    (bband : beta.Contains (signedSecondMoment P)) (apart : apartFromBinary mass beta) :
    0 < lowerAmountAt n P+upperAmountAt n P := by
  have variance : 0 < totalCondVariance P := by
    by_contra! h
    have zero := le_antisymm h (totalCondVariance_nonneg P)
    have lo := law.signedSecondMoment_ge
    have hi := law.signedSecondMoment_le
    change 1-2*(P (Ioi 0):ℝ)-2*(1-(P (Ioi 0):ℝ))*totalCondVariance P ≤ _ at lo
    change _ ≤ 1-2*(P (Ioi 0):ℝ)+2*(P (Ioi 0):ℝ)*totalCondVariance P at hi
    rw [zero,mul_zero,sub_zero] at lo
    rw [zero,mul_zero,add_zero] at hi
    have pr : mass.Contains (P (Ioi 0):ℝ) := by simpa only [probMeasure_coe_eq_measureReal] using pband
    rcases of_decide_eq_true apart with below | above
    · have h := (Rat.cast_lt (K:=ℝ)).mpr below
      push_cast at h
      linarith only [h,lo,pr.2,bband.2]
    · have h := (Rat.cast_lt (K:=ℝ)).mpr above
      push_cast at h
      linarith only [h,hi,pr.1,bband.1]
  have id : lowerAmountAt n P+upperAmountAt n P = (n:ℝ)*(totalCondVariance P)/(gap P)^2 := by
    obtain ⟨neg,pos⟩ := sign_second law
    unfold lowerAmountAt upperAmountAt
    rw [mul_assoc,mul_assoc,neg,pos,← law.posCondVariance_add_negCondVariance]
    ring
  rw [id]
  exact div_pos (mul_pos (Nat.cast_pos.mpr hn) variance) (sq_pos_of_pos (gap_pos law))

end Sharp.UniformTail
#print axioms Sharp.UniformTail.positive_noise
