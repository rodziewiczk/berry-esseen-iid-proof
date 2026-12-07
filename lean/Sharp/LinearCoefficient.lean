module

public import Sharp.FourthBounds
public import Sharp.RegressionMoments

/-! Enclose K₁ in two ways. The covariance of two regression residuals
gives one interval. The signed difference of the one-sided fourth
moments gives the other. The intersection prices the same coefficient. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp

def MomentCell.mixed (c : MomentCell) : RationalRange :=
  ⟨min (c.rho.lo*c.gamma.lo) (c.rho.hi*c.gamma.lo),
   max (c.rho.lo*c.gamma.hi) (c.rho.hi*c.gamma.hi)⟩

private theorem mixed_sound {c : MomentCell} {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h : c.Contains P) : c.mixed.Contains (thirdAbsoluteMoment P * thirdSignedMoment P) := by
  have extremal (z : ℚ) :
      min ((c.rho.lo:ℝ)*z) ((c.rho.hi:ℝ)*z) ≤ thirdAbsoluteMoment P*z ∧
      thirdAbsoluteMoment P*z ≤ max ((c.rho.lo:ℝ)*z) ((c.rho.hi:ℝ)*z) := by
    rcases le_total (0:ℝ) z with hz | hz
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1.1 hz),
        (mul_le_mul_of_nonneg_right h.1.2 hz).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.1.2 hz),
        (mul_le_mul_of_nonpos_right h.1.1 hz).trans (le_max_left _ _)⟩
  unfold MomentCell.mixed RationalRange.Contains
  push_cast
  exact ⟨(extremal _).1.trans (mul_le_mul_of_nonneg_left h.2.2.1 law.thirdAbsoluteMoment_pos.le),
    (mul_le_mul_of_nonneg_left h.2.2.2 law.thirdAbsoluteMoment_pos.le).trans (extremal _).2⟩

def MomentCell.residualA (c : MomentCell) (M : ℚ) := M-1-c.gamma.absFloor^2
def MomentCell.residualD (c : MomentCell) (M : ℚ) := M-c.rho.lo^2-c.beta.absFloor^2

def MomentCell.regressionBand (c : MomentCell) (M : ℚ) : RationalRange :=
  let e := RationalRoot.upper (c.residualA M*c.residualD M)
  ⟨-2*c.beta.hi-c.mixed.hi/2-e, -2*c.beta.lo-c.mixed.lo/2+e⟩

theorem MomentCell.regression_sound {c : MomentCell} {P : ProbabilityMeasure ℝ} {M L R : ℚ}
    (law : StandardizedLaw P) (h : c.Contains P) (r₀ : 0 ≤ c.rho.lo) (rad : SignRadii P L R)
    (cap : fourthMoment P ≤ M) :
    0 ≤ c.residualA M ∧ 0 ≤ c.residualD M ∧ (c.regressionBand M).Contains (k1Moment P) := by
  obtain ⟨γ₀,γ₁⟩ := RationalRange.absFloor_sound h.2.2
  obtain ⟨β₀,β₁⟩ := RationalRange.absFloor_sound h.2.1
  have γ := pow_le_pow_left₀ γ₀ γ₁ 2
  have β := pow_le_pow_left₀ β₀ β₁ 2
  rw [sq_abs] at γ β
  have ρ := pow_le_pow_left₀ ((Rat.cast_nonneg (K:=ℝ)).mpr r₀) h.1.1 2
  obtain ⟨a₀,d₀,det⟩ := residual_covariance law rad
  let B := signedFourthMoment P-signedSecondMoment P-thirdAbsoluteMoment P*thirdSignedMoment P
  have a : fourthMoment P-1-thirdSignedMoment P^2 ≤ (c.residualA M:ℝ) := by
    unfold residualA; push_cast; linarith only [cap,γ]
  have d : fourthMoment P-signedSecondMoment P^2-thirdAbsoluteMoment P^2 ≤ (c.residualD M:ℝ) := by
    unfold residualD; push_cast; linarith only [cap,ρ,β]
  have A : 0 ≤ c.residualA M := by exact_mod_cast a₀.trans a
  have D : 0 ≤ c.residualD M := by exact_mod_cast d₀.trans d
  have upper : B^2 ≤ (c.residualA M:ℝ)*c.residualD M := det.trans (mul_le_mul a d d₀ (a₀.trans a))
  obtain ⟨_,_,rootPos,rootBound⟩ := RationalRoot.brackets (mul_nonneg A D)
  let err := RationalRoot.upper (c.residualA M*c.residualD M)
  have err₀ : (0:ℝ) ≤ err := by exact_mod_cast rootPos.le
  have err₂ : (c.residualA M:ℝ)*c.residualD M < (err:ℝ)^2 := by exact_mod_cast rootBound
  have residual : |B| ≤ (err:ℝ) := by nlinarith only [upper,err₂,err₀,sq_abs B,abs_nonneg B]
  have terms := abs_le.mp residual
  obtain ⟨mixLo,mixHi⟩ := mixed_sound law h
  refine ⟨A,D,?_⟩
  change ((-2*c.beta.hi-c.mixed.hi/2-err:ℚ):ℝ) ≤ _ ∧ _ ≤ ((-2*c.beta.lo-c.mixed.lo/2+err:ℚ):ℝ)
  unfold k1Moment k1FromMoments
  push_cast
  dsimp only [B] at terms
  constructor <;> linarith only [terms.1,terms.2,mixLo,mixHi,h.2.1.1,h.2.1.2]

private theorem signed_fourth_split {P : ProbabilityMeasure ℝ} {L R : ℚ} (rad : SignRadii P L R) :
    signedFourthMoment P = posFourthMoment P-negFourthMoment P := by
  have h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ) := by
    simpa only [abs_four] using integrable_abs_pow_of_ae_abs_le rad.global 4
  rw [signedFourthMoment,← integral_add_compl measurableSet_Ioi (integrable_mul_abs_cube_of_fourth h4),
    setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)]
  have hp : EqOn (fun x : ℝ => x*|x|^3) (fun x => x^4) (Ioi 0) := by
    intro x hx; dsimp; rw [abs_of_pos hx]; ring
  have hn : EqOn (fun x : ℝ => x*|x|^3) (fun x => -(x^4)) (Iio 0) := by
    intro x hx; dsimp; rw [abs_of_neg hx]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hp,setIntegral_congr_fun measurableSet_Iio hn,integral_neg]
  rfl

def MomentCell.directBand (c : MomentCell) (L R : ℚ) : RationalRange :=
  let pos := c.positive.fourthBand R c.meanBand.hi
  let neg := c.negative.fourthBand L c.meanBand.hi
  ⟨pos.lo-neg.hi-3*c.beta.hi-3*c.mixed.hi/2, pos.hi-neg.lo-3*c.beta.lo-3*c.mixed.lo/2⟩

def MomentCell.linearBand (c : MomentCell) (L R : ℚ) : RationalRange :=
  let one := c.regressionBand (c.fourthCeiling L R)
  let two := c.directBand L R
  ⟨max one.lo two.lo, min one.hi two.hi⟩

theorem MomentCell.linear_sound {c : MomentCell} {P : ProbabilityMeasure ℝ} {L R : ℚ}
    (law : StandardizedLaw P) (h : c.Contains P) (r₀ : 0 ≤ c.rho.lo) (rad : SignRadii P L R) :
    (c.linearBand L R).Contains (k1Moment P) := by
  obtain ⟨p,n,total⟩ := c.fourth_sound law h rad
  obtain ⟨_,_,reg⟩ := c.regression_sound law h r₀ rad total
  obtain ⟨mixLo,mixHi⟩ := mixed_sound law h
  have direct : (c.directBand L R).Contains (k1Moment P) := by
    unfold directBand k1Moment k1FromMoments RationalRange.Contains
    rw [signed_fourth_split rad]
    push_cast
    constructor <;> linarith only [p.interval.1,p.interval.2,n.interval.1,n.interval.2,
      mixLo,mixHi,h.2.1.1,h.2.1.2]
  unfold linearBand RationalRange.Contains
  push_cast
  exact ⟨max_le reg.1 direct.1,le_min reg.2 direct.2⟩

end Sharp
