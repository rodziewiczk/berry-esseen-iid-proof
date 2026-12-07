module

public import integration.StripTriangle

/-! The two noise amounts spend the same scaled defect nD. The Bernoulli
part already costs n times its price; the amount left for noise decreases
as the sample size increases. This is the source of the index ceiling. -/

@[expose] public section
noncomputable section
open Real MeasureTheory BerryEsseen Sharp.IidCounts Sharp.ClusterSide
namespace Sharp.UniformTail

theorem weighted_noise {n : ℕ} {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {g : BoundedSupportGap P} {s : StripData} {a : Geometry} (h : FinalGeometry g s a)
    (cap : (s.next a).theta < 1) {A : ℝ} (defect : (n:ℝ)*supportGapDefect P ≤ A) :
    let c := s.prices a
    (c.negative:ℝ)*lowerAmountAt n P+(c.positive:ℝ)*upperAmountAt n P ≤
      (s.weightCap a:ℝ)*(A-(n:ℝ)*c.base) := by
  intro c
  obtain ⟨_,scale,_⟩ := h.scale law cap
  have guard := h.guard
  simp only [StripData.roundGuard,Bool.and_eq_true,decide_eq_true_eq] at guard
  have minpos := guard.2.2.2.2.2.2.2
  have lp : 0 ≤ (c.negative:ℝ) := (Rat.cast_nonneg (K:=ℝ)).mpr (minpos.le.trans (min_le_left _ _))
  have rp : 0 ≤ (c.positive:ℝ) := (Rat.cast_nonneg (K:=ℝ)).mpr (minpos.le.trans (min_le_right _ _))
  let cost := (c.negative:ℝ)*negCondVariance P+(c.positive:ℝ)*posCondVariance P
  have cost0 : 0 ≤ cost := add_nonneg (mul_nonneg lp (negCondVariance_nonneg P)) (mul_nonneg rp (posCondVariance_nonneg P))
  have paid := mul_le_mul_of_nonneg_left h.rounded.paid.variances (Nat.cast_nonneg (α:=ℝ) n)
  have rem : (n:ℝ)*cost ≤ A-(n:ℝ)*c.base := by linarith only [paid,defect]
  have moments := sign_second law
  have left : lowerAmountAt n P = n*negCondVariance P/(gap P)^2 := by
    unfold lowerAmountAt;rw [mul_assoc,moments.1];ring
  have right : upperAmountAt n P = n*posCondVariance P/(gap P)^2 := by
    unfold upperAmountAt;rw [mul_assoc,moments.2];ring
  rw [left,right]
  calc
    _ = (1/(gap P)^2)*((n:ℝ)*cost) := by dsimp only [cost];ring
    _ ≤ _ := mul_le_mul scale rem (mul_nonneg (Nat.cast_nonneg n) cost0)
      ((by positivity : 0 ≤ 1/(gap P)^2).trans scale)

/-- A positive noise amount forces a strictly positive residual. At or
above the index ceiling the whole positive-noise branch is impossible. -/
theorem below_ceiling {n b A l r L U W : ℝ} (bpos : 0 < b) (wpos : 0 < W)
    (lp : 0 < l) (rp : 0 < r) (ln : 0 ≤ L) (un : 0 ≤ U) (noisy : 0 < L+U)
    (budget : l*L+r*U ≤ W*(A-n*b)) : n < A/b := by
  have spend : 0 < l*L+r*U := by
    have := mul_pos (lt_min lp rp) noisy
    linarith only [this,mul_le_mul_of_nonneg_right (min_le_left l r) ln,
      mul_le_mul_of_nonneg_right (min_le_right l r) un]
  have residual := pos_of_mul_pos_right (spend.trans_le budget) wpos.le
  exact (lt_div_iff₀ bpos).mpr (by linarith only [residual])

end Sharp.UniformTail
#print axioms Sharp.UniformTail.weighted_noise
