module

public import Sharp.MomentCover
public import Sharp.RationalRoot

/-! Project an initial (ρ, β, γ) box onto the common first moment of
the two signs and the probability of the positive sign. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp

structure MomentCell where
  rho : RationalRange
  beta : RationalRange
  gamma : RationalRange

def MomentCell.Contains (c : MomentCell) (P : ProbabilityMeasure ℝ) : Prop :=
  c.rho.Contains (thirdAbsoluteMoment P) ∧ c.beta.Contains (signedSecondMoment P) ∧
    c.gamma.Contains (thirdSignedMoment P)

def RationalRange.absFloor (r : RationalRange) : ℚ := max 0 (max r.lo (-r.hi))

theorem RationalRange.absFloor_sound {r : RationalRange} {x : ℝ} (h : r.Contains x) :
    0 ≤ (r.absFloor:ℝ) ∧ (r.absFloor:ℝ) ≤ |x| := by
  unfold absFloor
  push_cast
  exact ⟨le_max_left _ _,max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
    ((neg_le_neg h.2).trans (neg_le_abs _)))⟩

structure SignBand where
  second : RationalRange
  third : RationalRange

def MomentCell.positive (c : MomentCell) : SignBand :=
  ⟨⟨(1+c.beta.lo)/2,(1+c.beta.hi)/2⟩,
   ⟨max 0 ((c.rho.lo+c.gamma.lo)/2), (c.rho.hi+c.gamma.hi)/2⟩⟩

def MomentCell.negative (c : MomentCell) : SignBand :=
  ⟨⟨(1-c.beta.hi)/2,(1-c.beta.lo)/2⟩,
   ⟨max 0 ((c.rho.lo-c.gamma.hi)/2), (c.rho.hi-c.gamma.lo)/2⟩⟩

def SignBand.Contains (s : SignBand) (a b : ℝ) : Prop :=
  s.second.Contains a ∧ s.third.Contains b

theorem MomentCell.signs_sound {c : MomentCell} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (h : c.Contains P) :
    c.positive.Contains (posSecondMoment P) (posThirdMoment P) ∧
    c.negative.Contains (negSecondMoment P) (negThirdMoment P) := by
  obtain ⟨⟨r,R⟩,⟨b,B⟩,⟨g,G⟩⟩ := h
  have pos := law.pos_and_neg_thirdMoment_pos
  rw [posThirdMoment_eq law,negThirdMoment_eq law] at pos
  simp only [SignBand.Contains,positive,negative,RationalRange.Contains,Set.mem_Icc,
    posSecondMoment_eq law,negSecondMoment_eq law,posThirdMoment_eq law,negThirdMoment_eq law,
    Rat.cast_max,Rat.cast_one,Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_sub,max_le_iff]
  refine ⟨⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩,⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩⟩ <;> linarith only [r,R,b,B,g,G,pos.1,pos.2]

/-- x² ≤ y z with 0 < z implies a lower bound on y from
just a lower bound on x and a positive upper bound on z. -/
private theorem square_price {a m b : ℝ} {l u : ℚ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hb : 0 < b) (low : (l:ℝ) ≤ a) (high : b ≤ u) (moment : a^2 ≤ m*b) :
    (((max 0 l) ^ 2 / u : ℚ):ℝ) ≤ m := by
  push_cast
  apply (div_le_iff₀ (hb.trans_le high)).mpr
  exact (pow_le_pow_left₀ (le_max_left 0 _) (max_le ha low) 2).trans
    (moment.trans (mul_le_mul_of_nonneg_left high hm))

def SignBand.meanFloor (s : SignBand) : ℚ := (max 0 s.second.lo) ^ 2 / s.third.hi

def MomentCell.meanFloor (c : MomentCell) : ℚ :=
  max ((1+c.beta.absFloor^2)/(2*c.rho.hi)) (max c.positive.meanFloor c.negative.meanFloor)

def MomentCell.meanBand (c : MomentCell) : RationalRange :=
  ⟨c.meanFloor,RationalRoot.upper (1-c.beta.absFloor^2)/2⟩

theorem MomentCell.mean_sound {c : MomentCell} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (h : c.Contains P) : c.meanBand.Contains (halfAbsMean P) := by
  obtain ⟨plus,minus⟩ := signs_sound law h
  obtain ⟨β₀,β₁⟩ := RationalRange.absFloor_sound h.2.1
  have bs := pow_le_pow_left₀ β₀ β₁ 2
  rw [sq_abs] at bs
  have ma := law.halfAbsMean_pos
  obtain ⟨p₂,n₂⟩ := law.pos_and_neg_secondMoment_pos
  obtain ⟨p₃,n₃⟩ := law.pos_and_neg_thirdMoment_pos
  have plusPrice := square_price p₂.le ma.le p₃ plus.1.1 plus.2.2 law.posSecondMoment_sq_le
  have minusPrice := square_price n₂.le ma.le n₃ minus.1.1 minus.2.2 law.negSecondMoment_sq_le
  have L := law.posSecondMoment_sq_le
  have R := law.negSecondMoment_sq_le
  rw [posSecondMoment_eq law] at L
  rw [negSecondMoment_eq law] at R
  have sum := posThirdMoment_add_negThirdMoment law
  have mixed : 1+signedSecondMoment P^2 ≤ 2*halfAbsMean P*thirdAbsoluteMoment P := by
    nlinarith only [L,R,congrArg (fun x => halfAbsMean P*x) sum]
  have r := h.1.2
  have r₀ := law.thirdAbsoluteMoment_pos.trans_le r
  have first : (((1+c.beta.absFloor^2)/(2*c.rho.hi):ℚ):ℝ) ≤ halfAbsMean P := by
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mixed,bs,mul_le_mul_of_nonneg_left r ma.le]
  have price := law.four_mul_halfAbsMean_sq_le.1
  have nonneg : 0 ≤ (1-c.beta.absFloor^2 : ℚ) := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    push_cast
    nlinarith only [bs,price,sq_nonneg (halfAbsMean P)]
  obtain ⟨_,_,rootPos,rootBound⟩ := RationalRoot.brackets nonneg
  have upper : (1:ℝ)-(c.beta.absFloor:ℝ)^2 < (RationalRoot.upper (1-c.beta.absFloor^2):ℝ)^2 := by
    exact_mod_cast rootBound
  have root₀ : (0:ℝ) < RationalRoot.upper (1-c.beta.absFloor^2) := by exact_mod_cast rootPos
  refine ⟨?_,?_⟩
  · change ((max _ (max _ _):ℚ):ℝ) ≤ _
    rw [Rat.cast_max,Rat.cast_max]
    exact max_le first (max_le plusPrice minusPrice)
  · change _ ≤ ((RationalRoot.upper _ / 2 : ℚ):ℝ)
    rw [Rat.cast_div,Rat.cast_ofNat]
    nlinarith only [upper,bs,price,root₀]

def MomentCell.massBand (c : MomentCell) : RationalRange :=
  ⟨c.meanFloor^2/c.positive.second.hi,1-c.meanFloor^2/c.negative.second.hi⟩

theorem MomentCell.mass_sound {c : MomentCell} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (h : c.Contains P) :
    c.massBand.Contains ((P : Measure ℝ).real (Set.Ioi 0)) := by
  obtain ⟨plus,minus⟩ := signs_sound law h
  have mean := mean_sound law h
  let p := (P : Measure ℝ).real (Set.Ioi 0)
  let q := (P : Measure ℝ).real (Set.Iio 0)
  have prob : p+q ≤ 1 := by
    have disjoint : Disjoint (Set.Ioi (0:ℝ)) (Set.Iio 0) :=
      Set.disjoint_left.mpr fun _ l r => lt_asymm l r
    dsimp only [p,q]
    rw [← measureReal_union disjoint measurableSet_Iio]
    exact measureReal_le_one
  have lo : 0 ≤ c.meanFloor := by
    apply le_trans _ (le_max_left _ _)
    have r : 0 < c.rho.hi := by exact_mod_cast law.thirdAbsoluteMoment_pos.trans_le h.1.2
    positivity
  have sq := pow_le_pow_left₀ ((Rat.cast_nonneg (K := ℝ)).mpr lo) mean.1 2
  obtain ⟨a,b⟩ := law.pos_and_neg_secondMoment_pos
  have posPrice := (div_le_iff₀ (a.trans_le plus.1.2)).mpr
    ((sq.trans law.halfAbsMean_sq_le_pos_prob_mul_second).trans
      (mul_le_mul_of_nonneg_left plus.1.2 (measureReal_nonneg (μ := (P : Measure ℝ)) (s := Set.Ioi 0))))
  have negPrice := (div_le_iff₀ (b.trans_le minus.1.2)).mpr
    ((sq.trans law.halfAbsMean_sq_le_neg_prob_mul_second).trans
      (mul_le_mul_of_nonneg_left minus.1.2 (measureReal_nonneg (μ := (P : Measure ℝ)) (s := Set.Iio 0))))
  change p+q ≤ 1 at prob
  change _ ≤ q at negPrice
  change _ ≤ p at posPrice
  unfold massBand RationalRange.Contains
  push_cast
  exact ⟨posPrice,by linarith only [prob,negPrice]⟩

/-- Quantities measured on one law after the first projection of a seed box. -/
structure MomentCell.Projected (c : MomentCell) (P : ProbabilityMeasure ℝ) : Prop where
  moments : c.Contains P
  mean : c.meanBand.Contains (halfAbsMean P)
  mass : c.massBand.Contains ((P : Measure ℝ).real (Set.Ioi 0))

theorem MomentCell.project {c : MomentCell} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (h : c.Contains P) : c.Projected P :=
  ⟨h, c.mean_sound law h, c.mass_sound law h⟩

end Sharp
