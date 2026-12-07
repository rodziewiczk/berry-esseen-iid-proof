module

public import integration.StripVariancePrice

/-! Enclosures of the three first moments used at every refinement.
The same argument for the odds applies to the positive and negative sides
by taking their respective complementary masses. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def complement (p : RationalRange) : RationalRange := ⟨1-p.hi,1-p.lo⟩

def signMean (p : RationalRange) (theta : ℚ) : RationalRange :=
  ⟨RationalRoot.lower ((1-theta)*p.lo/(1-p.lo)), RationalRoot.upper (p.hi/(1-p.hi))⟩

def firstMoment (p seed : RationalRange) (theta : ℚ) : RationalRange :=
  ⟨max (RationalRoot.lower ((1-theta)*p.bernoulliVariance.lo)) seed.lo,
   min (RationalRoot.upper p.bernoulliVariance.hi) seed.hi⟩

private theorem lower_root {lo : ℚ} {x : ℝ} (l : 0 ≤ lo) (h : (lo:ℝ) ≤ x^2) (x0 : 0 ≤ x) :
    (RationalRoot.lower lo:ℝ) ≤ x := by
  have root := RationalRoot.brackets l
  have sq : (RationalRoot.lower lo:ℝ)^2 ≤ (lo:ℝ) := by exact_mod_cast root.2.1
  exact (sq_le_sq₀ (by exact_mod_cast root.1) x0).mp (sq.trans h)

private theorem upper_root {hi : ℚ} {x : ℝ} (h : x^2 ≤ (hi:ℝ)) :
    x ≤ (RationalRoot.upper hi:ℝ) := by
  have hi0 : 0 ≤ hi := by exact_mod_cast (sq_nonneg x).trans h
  have root := RationalRoot.brackets hi0
  have endSq : (hi:ℝ) ≤ (RationalRoot.upper hi:ℝ)^2 := by exact_mod_cast root.2.2.2.le
  nlinarith only [h.trans endSq, (show (0:ℝ) < RationalRoot.upper hi by exact_mod_cast root.2.2.1)]

private theorem odds_mono {a b : ℝ} (h : a ≤ b) (hb : b < 1) : a/(1-a) ≤ b/(1-b) :=
  (div_le_div_iff₀ (sub_pos.mpr (h.trans_lt hb)) (sub_pos.mpr hb)).mpr (by linarith only [h])

private theorem signMean_sound {p : RationalRange} {T : ℚ} {prob θ x : ℝ}
    (l : 0 < p.lo) (r : p.hi < 1) (cap : T ≤ 1) (mass : p.Contains prob)
    (var0 : 0 ≤ θ) (varT : θ ≤ (T:ℝ)) (x0 : 0 ≤ x)
    (sq : x^2 = (1-θ)*(prob/(1-prob))) : (signMean p T).Contains x := by
  have l' : (0:ℝ) < p.lo := by exact_mod_cast l
  have r' : (p.hi:ℝ) < 1 := by exact_mod_cast r
  have lo : (1-T)*p.lo/(1-p.lo) ≥ 0 := by
    have order : p.lo ≤ p.hi := by exact_mod_cast mass.1.trans mass.2
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr cap) l.le) (sub_nonneg.mpr (order.trans r.le))
  have loOdds := odds_mono mass.1 (mass.2.trans_lt r')
  have hiOdds := odds_mono mass.2 r'
  have pr : 0 ≤ prob/(1-prob) := div_nonneg (l'.le.trans mass.1) (sub_nonneg.mpr (mass.2.trans r'.le))
  have t0 : 0 ≤ 1-(T:ℝ) := sub_nonneg.mpr (by exact_mod_cast cap)
  have lower := (mul_le_mul_of_nonneg_left loOdds t0).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left varT 1) pr)
  have upper := (mul_le_mul_of_nonneg_right (show 1-θ ≤ 1 by linarith only [var0]) pr).trans
    (by simpa only [one_mul] using hiOdds : 1*(prob/(1-prob)) ≤ (p.hi:ℝ)/(1-p.hi))
  constructor
  · apply lower_root lo _ x0
    rw [sq]; push_cast; simpa only [mul_div_assoc] using lower
  · apply upper_root
    rw [sq]; push_cast; exact upper

theorem means_sound {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {p seed : RationalRange} {T : ℚ} (l : 0 < p.lo) (r : p.hi < 1) (cap : T ≤ 1)
    (mass : p.Contains ((P:Measure ℝ).real (Ioi 0))) (var : totalCondVariance P ≤ (T:ℝ))
    (seedMean : seed.Contains (halfAbsMean P)) :
    (firstMoment p seed T).Contains (halfAbsMean P) ∧
    (signMean p T).Contains (negSignMeanMag P) ∧
    (signMean (complement p) T).Contains (posSignMeanMag P) := by
  let w := (P (Ioi 0):ℝ)
  have prob : p.Contains w := by simpa only [w,probMeasure_coe_eq_measureReal] using mass
  have hp : w ∈ Ioo (0:ℝ) 1 := by
    simpa only [w,probMeasure_coe_eq_measureReal] using law.real_positive_weight_mem_Ioo
  have q0 := sub_pos.mpr hp.2
  have θ0 := totalCondVariance_nonneg P
  have gap := Mixture.signGap_pos law
  have id := law.one_sub_totalCondVariance_eq
  have nSq : (negSignMeanMag P)^2 = (1-totalCondVariance P)*(w/(1-w)) := by
    rw [id]; change (Mixture.signGap P*w)^2 = Mixture.signGap P^2*w*(1-w)*(w/(1-w))
    field_simp [q0.ne']
  have pSq : (posSignMeanMag P)^2 = (1-totalCondVariance P)*((1-w)/(1-(1-w))) := by
    rw [id,sub_sub_cancel]; change (Mixture.signGap P*(1-w))^2 = Mixture.signGap P^2*w*(1-w)*((1-w)/w)
    field_simp [hp.1.ne']
  have mSq : halfAbsMean P^2 = (1-totalCondVariance P)*(w*(1-w)) :=
    ((eq_div_iff (mul_pos hp.1 q0).ne').mp law.one_sub_totalCondVariance_eq_halfAbsMean_sq_div).symm
  have vp := RationalRange.bernoulli_sound prob
  have lob : 0 ≤ p.bernoulliVariance.lo := by
    have order : p.lo ≤ p.hi := by exact_mod_cast prob.1.trans prob.2
    exact le_min (mul_nonneg l.le (sub_nonneg.mpr (order.trans r.le)))
      (mul_nonneg (l.le.trans order) (sub_nonneg.mpr r.le))
  have scale := sub_le_sub_left var 1
  have mLow := mul_le_mul scale vp.1 (by exact_mod_cast lob)
    (sub_nonneg.mpr law.totalCondVariance_lt_one.le)
  have mHigh := mul_le_mul_of_nonneg_right (show 1-totalCondVariance P ≤ 1 by linarith only [θ0])
    (mul_pos hp.1 q0).le
  have lower : (RationalRoot.lower ((1-T)*p.bernoulliVariance.lo):ℝ) ≤ halfAbsMean P := by
    apply lower_root (mul_nonneg (sub_nonneg.mpr cap) lob) _ law.halfAbsMean_pos.le
    rw [mSq]; push_cast; exact mLow
  have upper : halfAbsMean P ≤ (RationalRoot.upper p.bernoulliVariance.hi:ℝ) := by
    apply upper_root; rw [mSq]; exact mHigh.trans (by simpa only [one_mul] using vp.2)
  have other : (complement p).Contains (1-w) := by
    change ((1-p.hi:ℚ):ℝ) ≤ 1-w ∧ 1-w ≤ ((1-p.lo:ℚ):ℝ)
    push_cast
    exact ⟨sub_le_sub_left prob.2 1, sub_le_sub_left prob.1 1⟩
  refine ⟨⟨?_,?_⟩,signMean_sound l r cap prob θ0 var (mul_nonneg gap.le hp.1.le) nSq,
    signMean_sound (sub_pos.mpr r) (by change 1-p.lo < 1; linarith only [l]) cap other θ0 var
      (mul_nonneg gap.le q0.le) pSq⟩
  · change ((max _ _:ℚ):ℝ) ≤ _; push_cast; exact max_le lower seedMean.1
  · change _ ≤ ((min _ _:ℚ):ℝ); push_cast; exact le_min upper seedMean.2

end Sharp.ClusterSide
