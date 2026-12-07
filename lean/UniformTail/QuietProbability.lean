module

public import UniformTail.BinaryStrip
public import integration.BinaryClusterPrice
public import BerryEsseen.Probability.TwoPointDefectClassification

/-! For an exactly two-point law the defect is an explicit square in
the sign probability. A bounded scaled defect therefore forces the
sign mass towards the Esseen probability as the sample size grows. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ClusterSide
namespace Sharp.UniformTail

theorem quiet_squared_distance {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) :
    24*((P (Ioi 0):ℝ)-pstar)^2 ≤ supportGapDefect P := by
  let p : ℝ := P (Ioi 0)
  have hp := law.real_positive_weight_mem_Ioo
  have ref : P = standardizedBernoulli p hp := binary_of_nonpositive_noise hn law quiet
  have exactDefect : supportGapDefect P = bernoulliDefectProfile p :=
    (congrArg supportGapDefect ref).trans (supportGapDefect_standardizedBernoulli hp)
  rw [exactDefect]
  change 24*(p-pstar)^2 ≤ (6+2*Real.sqrt 10)*(p-pstar)^2/Real.sqrt (p*(1-p))
  have pos : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have vmax : p*(1-p) ≤ (1/2)^2 := by nlinarith only [sq_nonneg (p-1/2)]
  have scale := (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1/2)).mpr vmax
  have root : (3:ℝ) ≤ Real.sqrt 10 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr pos)).mpr
  calc
    _ ≤ 24*(p-pstar)^2*(1/2) := mul_le_mul_of_nonneg_left scale (by positivity)
    _ = 12*(p-pstar)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [root]) (sq_nonneg _)

theorem quiet_distance_of_budget {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) {B radius : ℚ}
    (budget : (n:ℝ)*supportGapDefect P ≤ (B:ℝ)) (positive : 0 ≤ radius)
    (price : B ≤ (N:ℚ)*24*radius^2) :
    |(P (Ioi 0):ℝ)-pstar| ≤ (radius:ℝ) := by
  let p : ℝ := P (Ioi 0)
  have size : (N:ℝ) ≤ n := by exact_mod_cast hn
  have bound : (N:ℝ)*(24*(p-pstar)^2) ≤ (B:ℝ) :=
    (mul_le_mul size (quiet_squared_distance (by omega) law quiet) (by positivity) (Nat.cast_nonneg n)).trans budget
  have stop := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at stop
  have half : (p-pstar)^2 ≤ (radius:ℝ)^2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (N:ℝ)*24)).mp
    linarith only [bound,stop]
  exact (sq_le_sq₀ (abs_nonneg _) ((Rat.cast_nonneg (K:=ℝ)).mpr positive)).mp (by rwa [sq_abs])

theorem star_bracket : pstar ∈ Icc (4188/10000:ℝ) (4189/10000) := by
  have low := sigma_bounds.1
  have high := sigma_bounds.2
  norm_num [sigmaLower,sigmaUpper] at low high
  unfold pstar
  constructor <;> linarith only [low,high]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_distance_of_budget
