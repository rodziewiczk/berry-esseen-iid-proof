module

public import Sharp.DefectFloor

/-! Inverting the one-cut inequality at the two nearest support points.
Rounding the square root down gives an interval strictly inside or equal
to the genuine gap. Its endpoints may carry mass. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp

structure InnerGap where
  left : ℚ
  right : ℚ

def InnerGap.root (m b gap : ℚ) : ℚ :=
  max 0 ((b+RationalRoot.lower (b^2+2/3*m*gap))/(2*m))

def MomentCell.innerGap (c : MomentCell) (defect : ℚ) : InnerGap :=
  let gap := c.gapBase-defect
  if 0 < gap then
    ⟨InnerGap.root c.meanBand.hi (-c.beta.hi) gap, InnerGap.root c.meanBand.hi c.beta.lo gap⟩
  else ⟨0,0⟩

theorem InnerGap.root_sound {m b gap : ℚ} (m₀ : 0 < m) (g₀ : 0 < gap)
    {u : ℝ} (pos : 0 < u) (cut : (gap:ℝ) ≤ 6*m*u^2-6*b*u) :
    (root m b gap:ℝ) ≤ u := by
  have m' : (0:ℝ) < m := by exact_mod_cast m₀
  have g' : (0:ℝ) < gap := by exact_mod_cast g₀
  have deriv : 0 < (m:ℝ)*u-b := by
    rcases lt_or_ge 0 ((m:ℝ)*u-b) with h | h
    · exact h
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h pos.le,cut,g']
  have r := RationalRoot.brackets (x := b^2+2/3*m*gap) (by positivity)
  let d := RationalRoot.lower (b^2+2/3*m*gap)
  have dsq : (d:ℝ)^2 ≤ (b:ℝ)^2+2/3*m*gap := by
    simpa only [d,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr r.2.1
  have upper : (d:ℝ) ≤ 2*m*u-b := by
    apply (sq_le_sq₀ (by exact_mod_cast r.1) (by nlinarith only [deriv,mul_nonneg m'.le pos.le])).mp
    nlinarith only [dsq,mul_le_mul_of_nonneg_left cut m'.le]
  unfold root
  push_cast
  exact max_le pos.le ((div_le_iff₀ (by positivity)).mpr (by linarith only [upper]))

/-- In a physical box the quadratic tests compare a cut with the same
mean and signed second moment as the rest of the seed projection. -/
theorem MomentCell.innerGap_endpoints {c : MomentCell} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (h : c.Contains P) {d : ℚ} {D A B : ℝ}
    (paid : D ≤ (d:ℝ)) (a : 0 < A) (b : 0 < B)
    (cuts : let G := Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-D
            G ≤ 6*halfAbsMean P*A^2+6*signedSecondMoment P*A ∧
            G ≤ 6*halfAbsMean P*B^2-6*signedSecondMoment P*B) :
    ((c.innerGap d).left:ℝ) ≤ A ∧ ((c.innerGap d).right:ℝ) ≤ B := by
  unfold innerGap
  dsimp only
  split_ifs with opens
  · have m := (c.mean_sound law h).2
    have m₀ : 0 < c.meanBand.hi := by exact_mod_cast law.halfAbsMean_pos.trans_le m
    have base := c.gapBase_sound law h
    constructor
    · apply InnerGap.root_sound m₀ opens a
      push_cast
      nlinarith only [base,paid,cuts.1,mul_le_mul_of_nonneg_right m (sq_nonneg A),
        mul_le_mul_of_nonneg_right h.2.1.2 a.le]
    · apply InnerGap.root_sound m₀ opens b
      push_cast
      nlinarith only [base,paid,cuts.2,mul_le_mul_of_nonneg_right m (sq_nonneg B),
        mul_le_mul_of_nonneg_right h.2.1.1 b.le]
  · simpa only [Rat.cast_zero] using And.intro a.le b.le

end Sharp
