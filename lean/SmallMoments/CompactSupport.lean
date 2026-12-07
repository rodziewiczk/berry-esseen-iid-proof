module

public import SmallMoments.CompactGaussian
public import Sharp.FixedIndexContact
public import Sharp.EsseenConstant
public import BerryEsseen.Analysis.PolynomialMomentFeasibility

/-! At a first violation in the conditioning range, both support rays end
before four. The Gaussian estimate comes from a signed spatial remainder. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.SmallMoments

private theorem scale_excess {n : ℝ} (hn : 10 ≤ n) : supportScaleExcess n ≤ 1/20 := by
  have pos : 0 < n-1 := by linarith
  have root := Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ n) pos.le)
  have sq : (20*n*Real.sqrt (n/(n-1)))^2 ≤ (20*n+11)^2 := by
    rw [mul_pow,root,← mul_div_assoc]
    apply (div_le_iff₀ pos).mpr
    nlinarith only [sq_nonneg (n-10),hn]
  have bound := (sq_le_sq₀ (mul_nonneg (by linarith : 0 ≤ 20*n) (Real.sqrt_nonneg _))
    (by linarith : 0 ≤ 20*n+11)).mp sq
  unfold supportScaleExcess supportScale
  linarith only [bound]

private theorem signed_moment_cap {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (moment : thirdAbsoluteMoment P ≤ 7361/4000) : |signedSecondMoment P| ≤ 2/3 := by
  by_contra! h
  let b := signedSecondMoment P
  have low : (2/3:ℝ)^2 ≤ b^2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (by norm_num) h.le 2
  have high := law.beta_moment_polynomial
  have rho := pow_le_pow_left₀ law.thirdAbsoluteMoment_pos.le moment 2
  have upper := mul_le_mul_of_nonneg_right rho
    (show 0 ≤ 1-b^2 by
      have h' := pow_le_pow_left₀ (abs_nonneg b) law.abs_signedSecondMoment_lt_one.le 2
      simpa only [sq_abs,one_pow,sub_nonneg] using h')
  have lower := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+(2/3:ℝ)^2)
    (show 1+(2/3:ℝ)^2 ≤ 1+b^2 by linarith only [low]) 2
  change (1+b^2)^2 ≤ _ at high
  nlinarith only [high,lower,upper,low]

/-- E.4 applies this once to the attaining law. There is no assumption
about the support of a generic standardized law with these moments. -/
theorem first_violation_support_four {n : ℕ} (hn : 10 ≤ n) {P : ProbabilityMeasure ℝ}
    {H : ℝ} (first : FixedIndex.FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    (moment : thirdAbsoluteMoment P ≤ 7361/4000) :
    ∀ t ∈ (P : Measure ℝ).support, |t| < 4 := by
  intro t ht
  by_contra! ray
  let z := |t|
  let r : ℝ := 7361/4000
  let price := -z^3 + 3/2*r*z^2 + 2*z + r/20
  have beta := signed_moment_cap first.law moment
  have lin := (le_abs_self (signedSecondMoment P*t)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right beta (abs_nonneg t)))
  have excess := scale_excess (n := (n:ℝ)) (by exact_mod_cast hn)
  have corr := mul_le_mul_of_nonneg_left excess first.law.thirdAbsoluteMoment_pos.le
  have quad := mul_le_mul_of_nonneg_right moment (sq_nonneg t)
  have upper : -|t|^3+3/2*thirdAbsoluteMoment P*t^2+3*signedSecondMoment P*t+
      thirdAbsoluteMoment P*supportScaleExcess n ≤ price := by
    dsimp [price,z,r]; rw [sq_abs]; linarith only [quad,lin,corr,moment]
  have z4 : 4 ≤ z := ray
  have excl : price ≤ 0 ∧ (2/5:ℝ)*(z^3/6-z/2+2/3)+1/4 + (819/2000)*price ≤ 0 := by
    dsimp only [price,r]
    generalize z = u at z4 ⊢
    obtain ⟨v,hv,rfl⟩ := le_iff_exists_nonneg_add.mp z4
    constructor <;> nlinarith only [hv,sq_nonneg v,pow_nonneg hv 3]
  have score : (819/2000:ℝ) ≤ optimalConstant n := by linarith only [Sharp.esseen_enclosure.1,bad]
  have charged := (mul_le_mul_of_nonneg_left upper (by linarith : 0 ≤ optimalConstant n)).trans
    (mul_le_mul_of_nonpos_right score excl.1)
  have gauss := gaussian_contact_on_ray (by omega : 2 ≤ n) H t (by linarith)
  change _ ≤ (2/5:ℝ)*(z^3/6-z/2+2/3)+1/4 at gauss
  linarith only [gauss,charged,first.contact t ht,excl.2]

theorem first_violation_ae_box {n : ℕ} (hn : 10 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (first : FixedIndex.FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    (moment : thirdAbsoluteMoment P ≤ 7361/4000) :
    ∀ᵐ x ∂(P : Measure ℝ), x ∈ Set.Icc (-4 : ℝ) 4 := by
  filter_upwards [(P : Measure ℝ).support_mem_ae] with x hx
  have h := abs_lt.mp (first_violation_support_four hn first bad moment x hx)
  exact ⟨h.1.le,h.2.le⟩

/-- Convert a raw CDF comparison at the attaining threshold to the target constant. -/
theorem score_le_of_raw_bound {n : ℕ} {P : ProbabilityMeasure ℝ} {H : ℝ}
    (first : FixedIndex.FirstViolation n P H) (k : ℚ)
    (row : rawSumCDF P n H-gaussianCDF (H/Real.sqrt n) ≤ (k:ℝ)*thirdAbsoluteMoment P)
    (square : k^2*(n:ℚ) ≤ (4097/10000:ℚ)^2) : optimalConstant n ≤ esseenConstant := by
  have root := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have bound : ((k:ℝ)*Real.sqrt n)^2 ≤ (4097/10000:ℝ)^2 := by
    rw [mul_pow,root]
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using
      (Rat.cast_le (K:=ℝ)).mpr square
  have scalar : (k:ℝ)*Real.sqrt n ≤ 4097/10000 := by
    by_contra! h
    nlinarith only [bound,mul_pos (sub_pos.mpr h) (by linarith : 0 < (k:ℝ)*Real.sqrt n+4097/10000)]
  have rho := first.law.thirdAbsoluteMoment_pos
  have weighted := mul_le_mul_of_nonneg_left row (div_nonneg (Real.sqrt_nonneg (n:ℝ)) rho.le)
  rw [first.attains] at weighted
  rw [show Real.sqrt (n:ℝ) / thirdAbsoluteMoment P * ((k:ℝ)*thirdAbsoluteMoment P) =
    (k:ℝ)*Real.sqrt n by field_simp [rho.ne']] at weighted
  linarith only [weighted,scalar,Sharp.esseen_enclosure.1]

end Sharp.SmallMoments
#print axioms Sharp.SmallMoments.first_violation_ae_box
