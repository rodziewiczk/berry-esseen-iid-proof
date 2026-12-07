module

public import integration.JointClusterCost
public import Sharp.SeedFeasibility
public import Sharp.DefectFloor

/-! Lower bound the Bernoulli defect uniformly over one closed probability
strip. A tangent pays the loss from scaling the two conditional means. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def sigmaUpper : ℚ := 3162277661/1000000000

theorem sigma_bounds : (sigmaLower:ℝ) ≤ Real.sqrt 10 ∧ Real.sqrt 10 ≤ (sigmaUpper:ℝ) := by
  have square := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  norm_num [sigmaLower,sigmaUpper]
  constructor <;> nlinarith only [square,Real.sqrt_nonneg 10]

def distance (p : RationalRange) : ℚ :=
  max 0 (max ((4-sigmaUpper)/2-p.hi) (p.lo-(4-sigmaLower)/2))

def binaryLower (p : RationalRange) : ℚ :=
  (6+2*sigmaLower)*(distance p)^2/RationalRoot.upper p.bernoulliVariance.hi

theorem binaryLower_sound {p : ℝ} {band : RationalRange} (h : band.Contains p) (inside : p ∈ Ioo 0 1) :
    0 ≤ binaryLower band ∧ (binaryLower band:ℝ) ≤ bernoulliDefectProfile p := by
  let v := p*(1-p)
  have vp : 0 < v := mul_pos inside.1 (sub_pos.mpr inside.2)
  have vmax := (RationalRange.bernoulli_sound h).2
  have top : 0 < band.bernoulliVariance.hi := by exact_mod_cast vp.trans_le vmax
  obtain ⟨_,_,root,square⟩ := RationalRoot.brackets top.le
  have rt : Real.sqrt v ≤ (RationalRoot.upper band.bernoulliVariance.hi:ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast root.le)).mpr (vmax.trans (by exact_mod_cast square.le))
  have d0 : 0 ≤ distance band := le_max_left _ _
  have d : (distance band:ℝ) ≤ |p-pstar| := by
    unfold distance pstar; push_cast
    apply max_le (abs_nonneg _)
    apply max_le
    · linarith only [sigma_bounds.2,h.2,neg_le_abs (p-(4-Real.sqrt 10)/2)]
    · linarith only [sigma_bounds.1,h.1,le_abs_self (p-(4-Real.sqrt 10)/2)]
  have smaller := pow_le_pow_left₀ (by exact_mod_cast d0) d 2
  rw [sq_abs] at smaller
  have scale : (0:ℚ) ≤ 6+2*sigmaLower := by norm_num [sigmaLower]
  refine ⟨div_nonneg (mul_nonneg scale (sq_nonneg _)) root.le,?_⟩
  unfold binaryLower bernoulliDefectProfile
  push_cast
  apply div_le_div₀ (mul_nonneg (by positivity) (sq_nonneg _)) _ (Real.sqrt_pos.mpr vp) rt
  exact mul_le_mul (by linarith only [sigma_bounds.1]) smaller (sq_nonneg _) (by positivity)

theorem tangent_price {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {b : ℝ}
    (nonneg : 0 ≤ b) (base : b ≤ bernoulliDefectProfile (P (Ioi 0):ℝ)) :
    b-(3/2)*b*totalCondVariance P ≤ binaryPart P := by
  let z := Real.sqrt (1-totalCondVariance P)
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have v0 := sub_nonneg.mpr law.totalCondVariance_lt_one.le
  have sq : z^2 = 1-totalCondVariance P := Real.sq_sqrt v0
  have tangent : 1-3/2*totalCondVariance P ≤ (1-totalCondVariance P)*z := by
    nlinarith only [sq,mul_nonneg (sq_nonneg (z-1)) (show 0 ≤ 2*z+1 by linarith only [z0]),
      congrArg (fun x : ℝ => x*z) sq]
  have scaled := mul_le_mul_of_nonneg_right tangent nonneg
  have floor := mul_le_mul_of_nonneg_left base (mul_nonneg v0 z0)
  unfold binaryPart
  change _ ≤ (1-totalCondVariance P)*z*_
  nlinarith only [scaled,floor]

end Sharp.ClusterSide
