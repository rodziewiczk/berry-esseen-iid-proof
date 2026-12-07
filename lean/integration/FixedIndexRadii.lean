module

public import integration.ThresholdRay
public import Sharp.SignedSeed

/-! A support radius may be inherited. A strict improvement is checked
over the entire interval removed, for the current optimizer and threshold. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp.FixedIndex

def keepRadius (e : SupportRay.Envelope) (U : ℚ) (sg : Bool) (rho beta M old new : ℚ) : Bool :=
  decide (old ≤ new) || e.thresholdCheck U sg rho beta M new old

private theorem keepRadius_sound {e : SupportRay.Envelope} {U : ℚ}
    {P : ProbabilityMeasure ℝ} {H t x : ℝ} (f : FirstViolation (e.previous+1) P H)
    (valid : e.valid) (bound : optimalConstant (e.previous+1) ≤ (U:ℝ))
    (bad : esseenConstant < optimalConstant (e.previous+1))
    (point : t ∈ (P:Measure ℝ).support) {sg : Bool} (dir : t = (SupportRay.direction sg:ℝ)*x)
    (size : |t| = x) {rho beta M old new : ℚ} (check : keepRadius e U sg rho beta M old new)
    (cap : |H| ≤ (M:ℝ)) (m : thirdAbsoluteMoment P ≤ (rho:ℝ))
    (signed : signedSecondMoment P*t ≤ (beta:ℝ)*x) (upper : x ≤ (old:ℝ)) : x ≤ (new:ℝ) := by
  obtain inherit | tested := Bool.or_eq_true_iff.mp check
  · exact upper.trans ((Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true inherit))
  by_contra! lower
  have score : (SupportRay.score:ℝ) ≤ optimalConstant (e.previous+1) := by
    norm_num [SupportRay.score]; linarith only [esseen_enclosure.1,bad]
  have impossible := SupportRay.Envelope.thresholdCheck_sound valid tested cap lower.le upper score bound
  rw [← dir] at impossible
  have ex := (mul_le_mul_of_nonneg_left (SupportRay.Envelope.excess_bound valid) f.law.thirdAbsoluteMoment_pos.le).trans
    (mul_le_mul_of_nonneg_right m ((Rat.cast_nonneg (K:=ℝ)).mpr (of_decide_eq_true valid).2.2.2.2.2))
  have sq : t^2=x^2 := by rw [← sq_abs t,size]
  have price : -|t|^3+3/2*thirdAbsoluteMoment P*t^2+3*signedSecondMoment P*t+
      thirdAbsoluteMoment P*supportScaleExcess (↑(e.previous+1:ℕ)) ≤ e.momentCap rho beta x := by
    rw [size,sq,Nat.cast_add_one]
    unfold SupportRay.Envelope.momentCap
    linarith only [ex,mul_le_mul_of_nonneg_right m (sq_nonneg x),signed]
  linarith only [f.contact t point,impossible,mul_le_mul_of_nonneg_left price (esseenConstant_pos.trans bad).le]

theorem FirstViolation.refine_support {e : SupportRay.Envelope} {U : ℚ}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation (e.previous+1) P H)
    (valid : e.valid) (bound : optimalConstant (e.previous+1) ≤ (U:ℝ))
    (bad : esseenConstant < optimalConstant (e.previous+1))
    {L R left right rho M : ℚ} {beta : RationalRange} (start : SignRadii P L R)
    (cap : |H| ≤ (M:ℝ)) (m : thirdAbsoluteMoment P ≤ (rho:ℝ)) (signed : beta.Contains (signedSecondMoment P))
    (neg : keepRadius e U false rho (-beta.lo) M L left) (pos : keepRadius e U true rho beta.hi M R right) :
    SignRadii P left right := by
  have nonneg {sg : Bool} {b old new : ℚ} (old0 : 0 ≤ old) (c : keepRadius e U sg rho b M old new) :
      0 ≤ new := by
    obtain h | h := Bool.or_eq_true_iff.mp c
    · exact old0.trans (of_decide_eq_true h)
    · exact (by norm_num : (0:ℚ) ≤ 1).trans (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
  have ae : ∀ᵐ t ∂(P:Measure ℝ), t ∈ (P:Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  obtain ⟨l,r,ln,rp⟩ := start
  refine ⟨nonneg l neg,nonneg r pos,?_,?_⟩
  · filter_upwards [ae,ln] with t point prev ht
    have dir : t = (SupportRay.direction false:ℝ)*|t| := by simp [SupportRay.direction,abs_of_neg ht]
    apply keepRadius_sound f valid bound bad point dir rfl neg cap m _ (prev ht)
    rw [Rat.cast_neg,abs_of_neg ht]
    nlinarith only [mul_le_mul_of_nonpos_right signed.1 ht.le]
  · filter_upwards [ae,rp] with t point prev ht
    have dir : t = (SupportRay.direction true:ℝ)*|t| := by simp [SupportRay.direction,abs_of_pos ht]
    apply keepRadius_sound f valid bound bad point dir rfl pos cap m _ (prev ht)
    rw [abs_of_pos ht]; exact mul_le_mul_of_nonneg_right signed.2 ht.le

end Sharp.FixedIndex
