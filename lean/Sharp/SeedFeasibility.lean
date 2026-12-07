module

public import Sharp.LinearCoefficient

/-! The two consistency tests at the end of the initial moment projection.
Neither test can remove a box containing a standardized law with the stated
one-sided support. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp

def RationalRange.bernoulliVariance (r : RationalRange) : RationalRange :=
  let l := r.lo*(1-r.lo)
  let h := r.hi*(1-r.hi)
  ⟨min l h, if r.lo ≤ 1/2 ∧ 1/2 ≤ r.hi then 1/4 else max l h⟩

theorem RationalRange.bernoulli_sound {r : RationalRange} {p : ℝ} (h : r.Contains p) :
    r.bernoulliVariance.Contains (p*(1-p)) := by
  have rise : p + r.lo ≤ 1 → (r.lo:ℝ)*(1-r.lo) ≤ p*(1-p) := by
    intro hp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hp)]
  have fall : 1 ≤ p + r.hi → (r.hi:ℝ)*(1-r.hi) ≤ p*(1-p) := by
    intro hp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hp)]
  constructor
  · change ((min _ _:ℚ):ℝ) ≤ _
    push_cast
    rcases le_total (p+(r.lo:ℝ)) 1 with hp | hp
    · exact (min_le_left _ _).trans (rise hp)
    · exact (min_le_right _ _).trans (fall (by linarith only [hp,h.1,h.2]))
  · unfold bernoulliVariance
    split_ifs with middle
    · push_cast
      nlinarith only [sq_nonneg (p-1/2)]
    push_cast
    rcases le_or_gt r.lo (1/2) with small | big
    · have upper : r.hi < (1/2:ℚ) := lt_of_not_ge (fun hh => middle ⟨small,hh⟩)
      have small' : (r.hi:ℝ) < 1/2 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr upper
      apply le_trans _ (le_max_right _ _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.2)
        (show 0 ≤ 1-p-(r.hi:ℝ) by linarith only [small',h.2])]
    · have big' : (1/2:ℝ) < r.lo := by simpa using (Rat.cast_lt (K:=ℝ)).mpr big
      apply le_trans _ (le_max_left _ _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.1)
        (show 0 ≤ p+(r.lo:ℝ)-1 by linarith only [big',h.1])]

private theorem mean_variance {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) :
    let p := (P:Measure ℝ).real (Ioi 0)
    halfAbsMean P^2 ≤ p*(1-p) := by
  let p := (P:Measure ℝ).real (Ioi 0)
  let q := (P:Measure ℝ).real (Iio 0)
  have prob : p+q ≤ 1 := by
    have disjoint : Disjoint (Ioi (0:ℝ)) (Iio 0) := Set.disjoint_left.mpr fun _ hp hn => lt_asymm hp hn
    dsimp [p,q]
    rw [← measureReal_union disjoint measurableSet_Iio]
    exact measureReal_le_one
  have hpos : 0 ≤ p := measureReal_nonneg
  have hcomp : 0 ≤ 1-p := by
    have : p ≤ 1 := measureReal_le_one
    linarith
  have L : halfAbsMean P^2 ≤ p*posSecondMoment P := law.halfAbsMean_sq_le_pos_prob_mul_second
  have R : halfAbsMean P^2 ≤ (1-p)*negSecondMoment P :=
    law.halfAbsMean_sq_le_neg_prob_mul_second.trans (mul_le_mul_of_nonneg_right
      (show q ≤ 1-p by linarith only [prob]) law.pos_and_neg_secondMoment_pos.2.le)
  have weight := congrArg (fun x : ℝ => p*(1-p)*x) (posSecondMoment_add_negSecondMoment law)
  change halfAbsMean P^2 ≤ p*(1-p)
  nlinarith only [mul_le_mul_of_nonneg_left L hcomp,mul_le_mul_of_nonneg_left R hpos,weight]

def MomentCell.fourthFloor (c : MomentCell) (L R : ℚ) : ℚ :=
  max (c.rho.lo^2) (max ((c.positive.fourthBand R c.meanBand.hi).lo +
    (c.negative.fourthBand L c.meanBand.hi).lo) (1+c.gamma.absFloor^2))

theorem MomentCell.feasible {c : MomentCell} {P : ProbabilityMeasure ℝ} {L R : ℚ}
    (law : StandardizedLaw P) (h : c.Contains P) (r₀ : 0 ≤ c.rho.lo) (rad : SignRadii P L R) :
    c.meanFloor^2 ≤ c.massBand.bernoulliVariance.hi ∧
      (c.fourthFloor L R:ℝ) ≤ fourthMoment P ∧ c.fourthFloor L R ≤ c.fourthCeiling L R := by
  let p := (P:Measure ℝ).real (Ioi 0)
  have var := RationalRange.bernoulli_sound (c.mass_sound law h)
  have mean := (c.mean_sound law h).1
  have nonneg : 0 ≤ c.meanFloor := by
    apply le_trans _ (le_max_left _ _)
    have hi : 0 < c.rho.hi := by exact_mod_cast law.thirdAbsoluteMoment_pos.trans_le h.1.2
    positivity
  have mv := (pow_le_pow_left₀ ((Rat.cast_nonneg (K:=ℝ)).mpr nonneg) mean 2).trans
    ((mean_variance law).trans var.2)
  obtain ⟨pos,neg,cap⟩ := c.fourth_sound law h rad
  obtain ⟨a,d,_⟩ := residual_covariance law rad
  have γ := RationalRange.absFloor_sound h.2.2
  have γsq := pow_le_pow_left₀ γ.1 γ.2 2
  rw [sq_abs] at γsq
  have ρsq := pow_le_pow_left₀ ((Rat.cast_nonneg (K:=ℝ)).mpr r₀) h.1.1 2
  have sum := posFourthMoment_add_negFourthMoment (P:=P)
    (by simpa only [abs_four] using integrable_abs_pow_of_ae_abs_le rad.global 4)
  have floor : (c.fourthFloor L R:ℝ) ≤ fourthMoment P := by
    unfold fourthFloor
    push_cast
    refine max_le ?_ (max_le ?_ ?_)
    · linarith only [ρsq,d,sq_nonneg (signedSecondMoment P)]
    · linarith only [sum,pos.interval.1,neg.interval.1]
    · linarith only [a,γsq]
  exact ⟨by exact_mod_cast mv,floor,by exact_mod_cast floor.trans cap⟩

end Sharp
