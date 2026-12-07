module

public import integration.ClusterMomentResidual
public import integration.BinaryMomentBand
import all integration.StripVariancePrice

/-! Enclosures of the original four moments used in conservation. The
signed moments subtract the entire negative-side interval, reversing
its two endpoints. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def MomentKind.signed : MomentKind → Bool
  | .beta | .gamma => true | .rho | .fourth => false

def MomentKind.term (k : MomentKind) (x : ℝ) : ℝ := match k with
  | .beta => x*|x| | .rho => |x|^3 | .gamma => x^3 | .fourth => |x|^4

def MomentKind.actual (k : MomentKind) (P : ProbabilityMeasure ℝ) := match k with
  | .beta => signedSecondMoment P | .rho => thirdAbsoluteMoment P
  | .gamma => thirdSignedMoment P | .fourth => fourthMoment P

def MomentKind.weight (k : MomentKind) : ℝ := if k.signed then -1 else 1

private theorem value_pos (k : MomentKind) {x : ℝ} (pos : 0 ≤ x) : k.term x = |x|^k.degree.nat := by
  cases k <;> simp [MomentKind.term,MomentKind.degree,Degree.nat,abs_of_nonneg pos,pow_two]

private theorem value_neg (k : MomentKind) {x : ℝ} (neg : x ≤ 0) : k.term x = k.weight*|x|^k.degree.nat := by
  cases k <;> simp [MomentKind.term,MomentKind.degree,MomentKind.weight,MomentKind.signed,Degree.nat,abs_of_nonpos neg] <;> ring

private theorem moment_split {P : ProbabilityMeasure ℝ} (k : MomentKind) {L R : ℚ} (radii : SignRadii P L R) :
    k.actual P = sideMoment P true k.degree + k.weight*sideMoment P false k.degree := by
  have abs4 (x : ℝ) : |x|^4 = x^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  have ai : Integrable (k.term) (P:Measure ℝ) := by
    apply (integrable_abs_pow_of_ae_abs_le radii.global k.degree.nat).mono'
    · cases k <;> unfold MomentKind.term <;> fun_prop
    · filter_upwards with x
      cases k <;> simp [MomentKind.term,MomentKind.degree,Degree.nat,Real.norm_eq_abs,pow_two]
  have id : k.actual P = ∫ x, k.term x ∂(P:Measure ℝ) := by
    cases k <;> first | rfl | simp [MomentKind.actual,MomentKind.term,fourthMoment,abs4]
  rw [id,← integral_add_compl measurableSet_Ioi ai]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => value_pos k (mem_Ioi.mp hx).le)
  · change (∫ x in (Ioi 0)ᶜ, k.term x ∂(P:Measure ℝ)) = k.weight*(∫ x in (Ioi 0)ᶜ, |x|^_ ∂(P:Measure ℝ))
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi.compl (fun x hx => value_neg k (not_lt.mp hx))

private theorem reference_split {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (k : MomentKind) :
    (1-totalCondVariance P)^(k.degree.power:ℝ)*k.reference (P (Ioi 0):ℝ) =
      meanMoment P true k.degree+k.weight*meanMoment P false k.degree := by
  have id : (∫ x, k.term (BerryEsseen.signMean P x) ∂(P:Measure ℝ)) =
      (1-totalCondVariance P)^(k.degree.power:ℝ)*k.reference (P (Ioi 0):ℝ) := by
    cases k with
    | beta => simpa [MomentKind.term,MomentKind.reference,MomentKind.degree,Degree.power] using law.integral_signMean_mul_abs
    | rho => simpa [MomentKind.term,MomentKind.reference,MomentKind.degree,Degree.power] using law.integral_abs_signMean_cube
    | gamma => simpa [MomentKind.term,MomentKind.reference,MomentKind.degree,Degree.power,skew] using law.integral_signMean_cube
    | fourth => simpa [MomentKind.term,MomentKind.reference,MomentKind.degree,Degree.power] using law.integral_signMean_four
  have n0 : Mixture.signCenter P < 0 := law.nonpositive_component_mean_neg
  have p0 : 0 < Mixture.signCenter P+Mixture.signGap P := by simpa [BerryEsseen.signMean] using law.signMean_pos_of_pos zero_lt_one
  rw [← id,integral_comp_signMean,value_pos k p0.le,value_neg k n0.le,abs_of_pos p0,abs_of_neg n0]
  have pm : (μ P true).real univ = (P (Ioi 0):ℝ) := by
    simp only [μ,region,ite_true,probMeasure_coe_eq_measureReal,measureReal_def,Measure.restrict_apply_univ]
  have nm : (μ P false).real univ = 1-(P (Ioi 0):ℝ) := by
    simp only [μ,region,Bool.false_eq_true,ite_false,probMeasure_coe_eq_measureReal,measureReal_def,Measure.restrict_apply_univ]
    change (P:Measure ℝ).real (Ioi 0)ᶜ = 1-(P:Measure ℝ).real (Ioi 0)
    rw [measureReal_compl measurableSet_Ioi,probReal_univ]
  simp only [meanMoment,pm,nm,center,ite_true,Bool.false_eq_true,ite_false,negSignMeanMag,posSignMeanMag,
    Mixture.signCenter_eq_neg_gap_mul_prob law]
  ring

def negativeBand (r : RationalRange) : RationalRange := ⟨-r.hi,-r.lo⟩

def StripData.originalMomentBand (s : StripData) (a : Geometry) (k : MomentKind) (base : RationalRange) : RationalRange :=
  let last := s.next a
  let pos := k.degree.kernelBand (signMean (complement s.p) a.theta) last.right s.rightRadius
  let neg := k.degree.kernelBand (signMean s.p a.theta) last.left s.leftRadius
  s.momentBand a k.degree base pos (if k.signed then negativeBand neg else neg)

theorem StripData.originalMoment_sound {s : StripData} {a : Geometry} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) {g : BoundedSupportGap P} (gl : g.left < 0) (gr : 0 < g.right)
    (data : s.Contains P) (prior : a.Contains g) (checks : s.roundGuard a)
    (k : MomentKind) {base : RationalRange} (reference : k.valid s.p base) :
    (s.originalMomentBand a k base).Contains (k.actual P) := by
  let c := s.prices a
  let z := s.next a
  obtain ⟨guard,l,r,cap,_,_,_,price⟩ :
      c.guard ∧ 0 < s.p.lo ∧ s.p.hi < 1 ∧ a.theta ≤ 1 ∧ 0 < c.move ∧
      0 ≤ c.negRaw ∧ 0 ≤ c.posRaw ∧ 0 < c.cheapest := by
    simpa only [roundGuard,Bool.and_eq_true,decide_eq_true_eq,c] using checks
  have paid := s.round_sound law gl gr data prior checks
  obtain ⟨l0,r0,lm0,rm0,_,_,_,_⟩ := of_decide_eq_true guard
  have lpos : 0 ≤ z.left := l0.trans (le_max_left _ _)
  have rpos : 0 ≤ z.right := r0.trans (le_max_left _ _)
  have nextCap : z.theta ≤ 1 := (min_le_left _ _).trans cap
  have pm : s.p.Contains (P (Ioi 0):ℝ) := by simpa only [probMeasure_coe_eq_measureReal] using data.mass
  have rb := k.reference_sound l r pm reference
  obtain ⟨_,neg,pos⟩ := means_sound law l r cap data.mass prior.variance data.mean
  obtain ⟨ls,rs⟩ := sign_support g gl gr data.radii
  have low := sideMoment_residual law false k.degree neg lm0 lpos
    (ls.mono fun _ hx => ⟨paid.next.left.trans hx.1,hx.2⟩)
  have high := sideMoment_residual law true k.degree pos rm0 rpos
    (rs.mono fun _ hx => ⟨paid.next.right.trans hx.1,hx.2⟩)
  simp [variance,z] at low high
  unfold originalMomentBand
  apply s.momentBand_sound law data paid (price.trans_le (min_le_right _ _)) (price.trans_le (min_le_left _ _)) nextCap k.degree rb
  dsimp only
  rw [reference_split law k,moment_split k data.radii]
  split <;> rename_i sign
  · simp only [MomentKind.weight,sign,ite_true,neg_one_mul,negativeBand,Rat.cast_neg]
    exact ⟨by linarith only [high.1,low.2],by linarith only [high.2,low.1]⟩
  · simp [MomentKind.weight,sign]
    exact ⟨by linarith only [high.1,low.1],by linarith only [high.2,low.2]⟩

end Sharp.ClusterSide
