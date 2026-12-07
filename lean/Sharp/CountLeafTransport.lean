module

public import Sharp.BinomialWindow
public import Sharp.PhysicalCountDomain
public import Sharp.GaussianVariancePrice

/-! Transport the Gaussian CDF from the Bernoulli variance to the actual
variance. For a negative displacement the signed charge is nonpositive;
in this case the lower density and upper variance enter the comparison. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp

def CountRectangle.varianceMaxWithNoise (r : CountRectangle) (d : CountDomain) (n : ℕ) : ℚ :=
  r.variance.hi+d.noise/n

def RationalRange.maxAbs (a : RationalRange) : ℚ := max (-a.lo) a.hi

theorem RationalRange.abs_le_maxAbs {a : RationalRange} {x : ℝ} (h : a.Contains x) :
    |x| ≤ (a.maxAbs:ℝ) := by
  rw [maxAbs,Rat.cast_max,Rat.cast_neg]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using h.1),
    h.2.trans (le_max_right _ _)⟩

def RationalRange.densityFloor (a : RationalRange) (v : ℚ) (n : ℕ) : ℚ :=
  (39894/100000)*max 0 (1-a.maxAbs^2/(2*n*v))

def checkVariancePrice (a : RationalRange) (v w q : ℚ) (n : ℕ) : Bool :=
  decide (0 < v ∧ v ≤ w ∧ 0 < RationalRoot.lower v ∧
    (if a.hi < 0 then q ≤ 0 ∧ a.densityFloor v n*a.hi ≤ q*(2*w*RationalRoot.upper w)
     else 0 ≤ q ∧ (39895/100000)*max 0 a.hi ≤ q*(2*v*RationalRoot.lower v)))

private theorem densityFloor_sound {n : ℕ} (hn : 0 < (n : ℝ)) {a : RationalRange} {v : ℚ} {D t : ℝ}
    (inWindow : a.Contains D) (vp : 0 < v) (vt : (v:ℝ) ≤ t) :
    (a.densityFloor v n:ℝ) ≤ ProbabilityTheory.gaussianPDFReal 0 1 (D/Real.sqrt (n*t)) := by
  have hr : (0:ℝ) < v := by exact_mod_cast vp
  have ht := hr.trans_le vt
  have sq : D^2 ≤ (a.maxAbs:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg D) (RationalRange.abs_le_maxAbs inWindow) 2
  have hs : (D/Real.sqrt (n*t))^2 ≤ (a.maxAbs:ℝ)^2/(n*(v:ℝ)) := by
    rw [div_pow,Real.sq_sqrt (by positivity)]
    exact div_le_div₀ (sq_nonneg _) sq (by positivity) (mul_le_mul_of_nonneg_left vt hn.le)
  have h := gaussian_density_lower hs
  unfold RationalRange.densityFloor
  push_cast
  convert h using 3
  ring

theorem checkVariancePrice_sound {n : ℕ} (hn : 0 < (n : ℝ)) {a : RationalRange} {v w q : ℚ} (test : checkVariancePrice a v w q n)
    {D t : ℝ} (hd : a.Contains D) (ht : t ∈ Icc (v:ℝ) w) : varianceSlope n D t ≤ (q:ℝ) := by
  obtain ⟨vp,vw,root,cap⟩ := of_decide_eq_true test
  have vr : (0:ℝ) < v := by exact_mod_cast vp
  have wr : (0:ℝ) < w := by exact_mod_cast vp.trans_le vw
  have sqrtLo := (RationalRoot.real_bounds vp.le).1
  have sqrtHi := (RationalRoot.real_bounds (vp.le.trans vw)).2
  by_cases neg : a.hi < 0
  · rw [ite_eq_left neg] at cap
    have hi : (a.hi:ℝ) ≤ 0 := by exact_mod_cast neg.le
    have nonneg : 0 ≤ (a.densityFloor v n:ℝ) := by
      exact_mod_cast (show 0 ≤ a.densityFloor v n from mul_nonneg (by norm_num) (le_max_left _ _))
    have slope := varianceSlope_negative (vr.trans_le ht.1) ht.2 hd.2 hi (densityFloor_sound hn hd vp ht.1) nonneg
    apply slope.trans
    apply (div_le_iff₀ (show 0 < 2*(w:ℝ)*Real.sqrt (w:ℝ) by positivity)).mpr
    have scale := mul_le_mul_of_nonneg_left sqrtHi (show (0:ℝ) ≤ 2*w by positivity)
    have price := mul_le_mul_of_nonpos_left scale ((Rat.cast_nonpos (K:=ℝ)).mpr cap.1)
    have bound := (Rat.cast_le (K:=ℝ)).mpr cap.2
    push_cast at bound
    linarith only [price,bound]
  · rw [ite_eq_right neg] at cap
    apply (varianceSlope_upper vr ht.1 hd.2).trans
    apply (div_le_iff₀ (show 0 < 2*(v:ℝ)*Real.sqrt (v:ℝ) by positivity)).mpr
    have scale := mul_le_mul_of_nonneg_left sqrtLo (show (0:ℝ) ≤ 2*v by positivity)
    have price := mul_le_mul_of_nonneg_left scale ((Rat.cast_nonneg (K:=ℝ)).mpr cap.1)
    have bound := (Rat.cast_le (K:=ℝ)).mpr cap.2
    push_cast at bound
    linarith only [price,bound]

theorem CountRectangle.physical_variances {n : ℕ} (hn : 0 < (n : ℝ)) {r : CountRectangle} {d : CountDomain}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P) (h : d.Realizes n P H)
    (hp : r.probability.Contains (p P)) :
    let v := p P*(1-p P)
    (r.variance.lo:ℝ) ≤ v ∧ v ≤ totalVariance P ∧ totalVariance P ≤ (r.varianceMaxWithNoise d n:ℝ) ∧
    totalVariance P-v = (lowerAmountAt n P+upperAmountAt n P)/n := by
  intro v
  have hb := law.real_positive_weight_mem_Ioo
  change p P ∈ Ioo (0:ℝ) 1 at hb
  have s₀ : 0 ≤ (1-p P)*second (lowerNoise P (gap P)) :=
    mul_nonneg (sub_nonneg.mpr hb.2.le) (integral_nonneg fun x => sq_nonneg x)
  have s₁ : 0 ≤ p P*second (upperNoise P (gap P)) := mul_nonneg hb.1.le (integral_nonneg fun x => sq_nonneg x)
  have top := varianceMax_sound hp
  refine ⟨varianceMin_sound hp,by dsimp only [v,totalVariance]; linarith only [s₀,s₁],?_,?_⟩
  · change _ ≤ ((varianceMax r.probability.lo r.probability.hi+d.noise/n:ℚ):ℝ)
    push_cast
    have rem := (le_div_iff₀ hn).mpr (show (totalVariance P-v)*n ≤ (d.noise:ℝ) by simpa only [mul_comm] using h.total)
    linarith only [top,rem]
  · dsimp only [v,lowerAmountAt,upperAmountAt,totalVariance]
    field_simp [hn.ne']
    ring

theorem CountRectangle.gaussian_transport {n : ℕ} (hn : 0 < (n : ℝ)) {r : CountRectangle} {d : CountDomain} {q : ℚ}
    (test : checkVariancePrice (r.displacementAt d n) r.variance.lo (r.varianceMaxWithNoise d n) q n)
    {P : ProbabilityMeasure ℝ} {H u : ℝ} (law : StandardizedLaw P) (h : d.Realizes n P H)
    (hp : r.probability.Contains (p P)) (coord : (r.count:ℝ)+u = n*p P+H/gap P)
    (hd : (r.displacementAt d n).Contains (r.count+u-n*p P)) :
    Real.sqrt n*(gaussianCDF ((r.count+u-n*p P)/Real.sqrt (n*(p P*(1-p P)))) -
      gaussianCDF (H/Real.sqrt n)) ≤ (q:ℝ)*((lowerAmountAt n P+upperAmountAt n P)/n) := by
  obtain ⟨low,ordered,high,eq⟩ := r.physical_variances hn law h hp
  have vp := (of_decide_eq_true test).1
  have pos : (0:ℝ) < r.variance.lo := by exact_mod_cast vp
  have loss := gaussian_variance_loss (n := n) hn (pos.trans_le low) ordered
    (fun t ht => checkVariancePrice_sound hn test hd ⟨low.trans ht.1,ht.2.trans high⟩)
  have hz := gaussian_coordinate law (n := n) (k := r.count) (Nat.cast_pos.mp hn) coord
  rwa [← hz,eq] at loss

end Sharp
