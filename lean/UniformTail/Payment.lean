module

public import UniformTail.CubicBudget
public import UniformTail.UniformPrices

/-! Payment of the Gaussian variance change by the increase in the absolute
third moment and the two stored prices. The target T may vary with n; only
its enclosure after rescaling by w^(3/2) is used. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

def paymentCheck (N : ℕ) (d : CountDomain) (phase : RationalRange) (s : Phase)
    (scale : RationalRange) (m : ℚ) : Bool :=
  let G := normalPrice d phase
  priceCheck s.lowerCluster scale m G (cubeBase N d false) (-d.separation) N &&
    priceCheck s.upperCluster scale m G (cubeBase N d true) d.separation N

theorem payment {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {d : CountDomain} {phase scale : RationalRange} {s : Phase} {m : ℚ}
    (checked : paymentCheck N d phase s scale m)
    {P : ProbabilityMeasure ℝ} {H T M : ℝ} (law : StandardizedLaw P) (box : d.Realizes n P H)
    (vpos : 0 < varianceFloor d) (sep : 0 < d.separation)
    (Tpos : 0 ≤ T) (amount : (m:ℝ) ≤ M) (band : scale.Contains (T/(Real.sqrt (totalVariance P))^3))
    {tl tu : ℝ} (htl : tl ∈ Icc (0:ℝ) 1) (htu : tu ∈ Icc (0:ℝ) 1)
    (leftSkew : conditionalMoment (lowerNoise P (gap P)) d.separation 3 =
      conditionalMoment (lowerNoise P (gap P)) d.separation 2*s.lowerCluster.skewAt tl)
    (rightSkew : conditionalMoment (upperNoise P (gap P)) d.separation 3 =
      conditionalMoment (upperNoise P (gap P)) d.separation 2*s.upperCluster.skewAt tu) :
    let L := lowerAmountAt n P
    let U := upperAmountAt n P
    let E := thirdAbsoluteMoment P-bernoulliMoment (p P*(1-p P))
    (normalPrice d phase:ℝ)*(L+U) ≤ n*T*E +
      n*M*(L*s.lowerCluster.priceAt tl+U*s.upperCluster.priceAt tu) := by
  intro L U E
  let c : ℝ := d.separation
  let A := (cubeBase N d false:ℝ)-c*s.lowerCluster.skewAt tl
  let B := (cubeBase N d true:ℝ)+c*s.upperCluster.skewAt tu
  let W := (Real.sqrt (totalVariance P))^3
  let S := T/W
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  obtain ⟨hl,hu,_,lo,vw,_,_⟩ := physical_variances hN hn law box
  have wpos : 0 < W := pow_pos (Real.sqrt_pos.mpr
    (((Rat.cast_pos (K:=ℝ)).mpr vpos).trans_le (lo.trans vw))) _
  have s0 : 0 ≤ S := div_nonneg Tpos wpos.le
  have sw : S*W = T := div_mul_cancel₀ _ wpos.ne'
  obtain ⟨lower,upper⟩ := Bool.and_eq_true_iff.mp checked
  have left : (normalPrice d phase:ℝ)-S*A ≤ n*M*s.lowerCluster.priceAt tl := by
    simpa only [A,c,Rat.cast_neg,neg_mul,← sub_eq_add_neg] using price_sound hn lower band amount htl
  have right : (normalPrice d phase:ℝ)-S*B ≤ n*M*s.upperCluster.priceAt tu :=
    price_sound hn upper band amount htu
  have raw : (L*A+U*B)/n ≤ E*W :=
    cubic_budget hN hn law box vpos sep leftSkew rightSkew
  have paid := mul_le_mul_of_nonneg_left ((div_le_iff₀ npos).mp raw) s0
  have units : S*(E*W*n) = n*T*E := by rw [← sw];ring
  rw [units] at paid
  linarith only [paid,mul_le_mul_of_nonneg_left left hl,mul_le_mul_of_nonneg_left right hu]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.payment
