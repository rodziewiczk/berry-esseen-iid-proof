module

public import Sharp.FourthMoment

/-! Rational fourth-moment bounds used by the initial box projection. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp

/-- If z dominates every tangent 2tl-t²u for t ≥ 0, the best tangent
is attained at max(0,l)/u when u is positive. For zero u, the same
inequalities force l ≤ 0. This is the zero-denominator test in Python. -/
private theorem tangent_price {l u z : ℝ} (hu : 0 ≤ u)
    (tangent : ∀ t : ℝ, 0 ≤ t → 2*t*l - t^2*u ≤ z) :
    (u = 0 → l ≤ 0) ∧ (max 0 l)^2/u ≤ z := by
  have z₀ : 0 ≤ z := by simpa using tangent 0 le_rfl
  constructor
  · intro hu₀
    by_contra! h
    let t := (z+1)/(2*l)
    have t₀ : 0 ≤ t := div_nonneg (by linarith) (by positivity)
    have eq : 2*t*l = z+1 := by dsimp [t]; field_simp
    have bound := tangent t t₀
    rw [eq,hu₀] at bound
    linarith
  · rcases eq_or_lt_of_le hu with h | hu'
    · simpa [← h] using z₀
    rcases le_or_gt l 0 with hl | hl
    · simpa [max_eq_left hl] using z₀
    rw [max_eq_right hl.le]
    have eq : 2*(l/u)*l-(l/u)^2*u = l^2/u := by field_simp; ring
    simpa only [eq] using tangent (l/u) (div_nonneg hl.le hu'.le)

def SignBand.correctionNumerator (s : SignBand) (R : ℚ) : ℚ :=
  R*s.second.lo - s.third.hi

def SignBand.correctionDenominator (s : SignBand) (R meanHi : ℚ) : ℚ :=
  R*meanHi - s.second.lo

def SignBand.fourthCorrection (s : SignBand) (R meanHi : ℚ) : ℚ :=
  (max 0 (s.correctionNumerator R))^2 / s.correctionDenominator R meanHi

def SignBand.fourthBand (s : SignBand) (R meanHi : ℚ) : RationalRange :=
  ⟨s.third.lo^2/s.second.hi, R*s.third.hi-s.fourthCorrection R meanHi⟩

structure SignBand.FourthBounds (s : SignBand) (R meanHi : ℚ) (b d : ℝ) : Prop where
  denominator : 0 ≤ s.correctionDenominator R meanHi
  zero_case : s.correctionDenominator R meanHi = 0 → s.correctionNumerator R ≤ 0
  interval : (s.fourthBand R meanHi).Contains d
  /-- Retain the actual third moment here: the sum over both signs is ρ. -/
  charged : d + (s.fourthCorrection R meanHi:ℝ) ≤ R*b

theorem SignBand.fourth_sound {s : SignBand} {m a b d : ℝ} {R meanHi : ℚ}
    (hR : 0 ≤ R) (ha : 0 < a) (hb : 0 ≤ s.third.lo) (hm : m ≤ meanHi)
    (band : s.Contains a b) (physical : FourthTangents R m a b d) :
    s.FourthBounds R meanHi b d := by
  have r₀ : 0 ≤ (R:ℝ) := by exact_mod_cast hR
  have a₀ := ha.trans_le band.1.2
  have floor := tangent_price a₀.le (z := d) (l := (s.third.lo:ℝ)) (by
    intro t ht
    have linear := mul_le_mul_of_nonneg_left band.2.1 (show 0 ≤ 2*t by positivity)
    have quad := mul_le_mul_of_nonneg_left band.1.2 (sq_nonneg t)
    linarith only [physical.lower t,linear,quad])
  have num : (s.correctionNumerator R:ℝ) ≤ R*a-b := by
    unfold correctionNumerator
    push_cast
    linarith only [mul_le_mul_of_nonneg_left band.1.1 r₀,band.2.2]
  have den : (R:ℝ)*m-a ≤ s.correctionDenominator R meanHi := by
    unfold correctionDenominator
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hm r₀,band.1.1]
  have den₀ := (sub_nonneg.mpr physical.second_le).trans den
  have corr := tangent_price den₀ (l := (s.correctionNumerator R:ℝ)) (z := (R:ℝ)*b-d) (by
    intro t ht
    have linear := mul_le_mul_of_nonneg_left num (show 0 ≤ 2*t by positivity)
    have quad := mul_le_mul_of_nonneg_left den (sq_nonneg t)
    linarith only [physical.upper t,linear,quad])
  have charge : (s.fourthCorrection R meanHi:ℝ) ≤ (R:ℝ)*b-d := by
    simpa only [fourthCorrection,Rat.cast_div,Rat.cast_pow,Rat.cast_max,Rat.cast_zero] using corr.2
  refine ⟨by exact_mod_cast den₀, ?_, ⟨?_,?_⟩, by linarith only [charge]⟩
  · intro hz
    have hz' : (s.correctionDenominator R meanHi:ℝ) = 0 := by exact_mod_cast hz
    exact_mod_cast corr.1 hz'
  · have hb' : (0:ℝ) ≤ s.third.lo := by exact_mod_cast hb
    simpa only [fourthBand,Rat.cast_div,Rat.cast_pow,max_eq_right hb'] using floor.2
  · change d ≤ ((R*s.third.hi-s.fourthCorrection R meanHi:ℚ):ℝ)
    push_cast
    linarith only [charge,mul_le_mul_of_nonneg_left band.2.2 r₀]

def MomentCell.fourthCeiling (c : MomentCell) (L R : ℚ) : ℚ :=
  min ((max L R)*c.rho.hi) (R*c.positive.third.hi + L*c.negative.third.hi)
    - c.positive.fourthCorrection R c.meanBand.hi - c.negative.fourthCorrection L c.meanBand.hi

theorem MomentCell.fourth_sound {c : MomentCell} {P : ProbabilityMeasure ℝ} {L R : ℚ}
    (law : StandardizedLaw P) (h : c.Contains P) (radii : SignRadii P L R) :
    c.positive.FourthBounds R c.meanBand.hi (posThirdMoment P) (posFourthMoment P) ∧
    c.negative.FourthBounds L c.meanBand.hi (negThirdMoment P) (negFourthMoment P) ∧
    fourthMoment P ≤ c.fourthCeiling L R := by
  obtain ⟨pos,neg⟩ := c.signs_sound law h
  obtain ⟨pt,nt⟩ := radii.tangents law
  obtain ⟨ap,an⟩ := law.pos_and_neg_secondMoment_pos
  obtain ⟨bp,bn⟩ := law.pos_and_neg_thirdMoment_pos
  have m := (c.mean_sound law h).2
  have p := SignBand.fourth_sound radii.right_nonneg ap (le_max_left _ _) m pos pt
  have n := SignBand.fourth_sound radii.left_nonneg an (le_max_left _ _) m neg nt
  have h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ) := by
    simpa only [abs_four] using integrable_abs_pow_of_ae_abs_le radii.global 4
  have sum := posFourthMoment_add_negFourthMoment h4
  have r₀ := (Rat.cast_nonneg (K := ℝ)).mpr radii.right_nonneg
  have l₀ := (Rat.cast_nonneg (K := ℝ)).mpr radii.left_nonneg
  let A := max (L:ℝ) R
  have bound : (R:ℝ)*posThirdMoment P+(L:ℝ)*negThirdMoment P ≤ A*(c.rho.hi:ℝ) := by
    calc
      _ ≤ A*posThirdMoment P+A*negThirdMoment P := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right _ _) bp.le)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) bn.le)
      _ = A*thirdAbsoluteMoment P := by rw [← mul_add,posThirdMoment_add_negThirdMoment law]
      _ ≤ _ := mul_le_mul_of_nonneg_left h.1.2 (l₀.trans (le_max_left _ _))
  refine ⟨p,n,?_⟩
  unfold fourthCeiling
  push_cast
  rw [le_sub_iff_add_le,le_sub_iff_add_le,le_min_iff]
  exact ⟨by linarith only [sum,p.charged,n.charged,bound],
    by linarith only [sum,p.charged,n.charged,mul_le_mul_of_nonneg_left pos.2.2 r₀,
      mul_le_mul_of_nonneg_left neg.2.2 l₀]⟩

end Sharp
