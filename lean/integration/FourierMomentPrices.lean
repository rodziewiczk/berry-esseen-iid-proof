module

public import Sharp.FourierPrices
public import Sharp.ThresholdQuadratic
public import BerryEsseen.Analysis.PearsonAndPairedRectangle

/-! Enclose the marginal's two Fourier coefficients at the exact
prices computed on a starting cell. The lower endpoint of the skew
interval is retained in both quadratic optimizations. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.LowFrequency

private theorem le_quadraticMaximum {lo hi slope curvature : ℚ} {t : ℝ}
    (hc : 0 < curvature) (h : t ∈ Set.Icc (lo:ℝ) hi) :
    t*((slope:ℝ)-curvature*t) ≤ (quadraticMaximum lo hi slope curvature:ℝ) := by
  unfold quadraticMaximum
  push_cast
  exact ThresholdQuadratic.peak_le ((Rat.cast_pos (K:=ℝ)).mpr hc) h

theorem coefficients {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {R M lo hi : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Set.Icc (lo:ℝ) hi) (rad : hi < R) :
    |fourierCoeffA P| ≤ (fourthPrice M lo:ℝ) ∧ |fourierCoeffZ P| ≤ (fifthPrice R M lo hi:ℝ) := by
  let t := |thirdSignedMoment P|
  let r := max R (2*hi)
  let slope := 10-2*M
  have rr : R ≤ r := le_max_left _ _
  have rg : 2*hi ≤ r := le_max_right _ _
  have r₀ : 0 < r-hi := sub_pos.mpr (rad.trans_le rr)
  have hi₀ : 0 ≤ hi := by exact_mod_cast (abs_nonneg _).trans skew.2
  have r₁ : 0 < r+lo := by linarith only [r₀,hi₀,lo₀]
  have h4 := integrable_fourth_of_ae_abs_le supp
  have pearson := law.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
  have loSq := pow_le_pow_left₀ ((Rat.cast_nonneg (K:=ℝ)).mpr lo₀) skew.1 2
  rw [sq_abs] at loSq
  constructor
  · unfold fourierCoeffA fourthPrice
    push_cast
    rw [abs_le]
    have lower : (M:ℝ)-3 ≤ max |3-(M:ℝ)| |2-(lo:ℝ)^2| :=
      (le_abs_self ((M:ℝ)-3)).trans ((abs_sub_comm _ _).le.trans (le_max_left _ _))
    have upper := (le_abs_self (2-(lo:ℝ)^2)).trans (le_max_right |3-(M:ℝ)| _)
    constructor <;> linarith only [four,pearson,loSq,lower,upper]
  · have twice : 2*t ≤ (r:ℝ) := by
      have h := (Rat.cast_le (K:=ℝ)).mpr rg
      push_cast at h
      linarith only [show t ≤ (hi:ℝ) from skew.2,h]
    have price := law.one_hundred_twenty_abs_fourierCoeffZ_le_max_cubics supp
      ((Rat.cast_le (K:=ℝ)).mpr rr) four twice
    have pos := le_quadraticMaximum (slope:=slope) r₀ skew
    have neg := le_quadraticMaximum (slope:=-slope) r₁ skew
    let a := quadraticMaximum lo hi slope (r-hi)
    let b := quadraticMaximum lo hi (-slope) (r+lo)
    change (t*(_-_*t)) ≤ (a:ℝ) at pos
    change (t*(_-_*t)) ≤ (b:ℝ) at neg
    dsimp [slope] at pos neg
    push_cast at pos neg
    have up : pearsonUpperCubic r M t ≤ (r:ℝ)*(M-1)+max (a:ℝ) b := by
      unfold pearsonUpperCubic
      nlinarith only [pos,le_max_left (a:ℝ) b,mul_le_mul_of_nonneg_right skew.2 (sq_nonneg t)]
    have down : pearsonLowerCubic r M t ≤ (r:ℝ)*(M-1)+max (a:ℝ) b := by
      unfold pearsonLowerCubic
      nlinarith only [neg,le_max_right (a:ℝ) b,mul_le_mul_of_nonneg_right skew.1 (sq_nonneg t)]
    change _ ≤ (((r*(M-1)+max a b)/120:ℚ):ℝ)
    push_cast
    exact (le_div_iff₀ (by norm_num)).mpr (by linarith only [price.trans (max_le up down)])

theorem clipped_fourth {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {R M : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) : fourthMoment P ≤ min (M:ℝ) ((R:ℝ)^2) := by
  apply le_min four
  have major : ∀ᵐ x ∂(P:Measure ℝ), x^4 ≤ (R:ℝ)^2*x^2 := by
    filter_upwards [supp] with x hx
    have xs := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at xs
    nlinarith only [mul_le_mul_of_nonneg_right xs (sq_nonneg x)]
  have bound := integral_mono_ae (integrable_fourth_of_ae_abs_le supp)
    (law.integrable_sq.const_mul ((R:ℝ)^2)) major
  rw [integral_const_mul,law.second_moment_one,mul_one] at bound
  exact bound

/-- Integrating (L-X²)(X²-t)² gives the sixth-moment cap at L=R².
The optimizer in t uses the smaller of the two known fourth-moment
ceilings. At radius one the support bound alone suffices. -/
theorem sixth_moment {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {R M : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) : sixthMoment P ≤ (sixthPrice R M:ℝ) := by
  have h4 := integrable_fourth_of_ae_abs_le supp
  have h6 := integrable_sixth_of_ae_abs_le supp
  unfold sixthPrice
  split_ifs with large
  · let L := (R:ℝ)^2
    let m := min (M:ℝ) L
    let t := (L-m)/(L-1)
    have R₁ : (1:ℝ) < R := by exact_mod_cast large
    have L₁ : 1 < L := by dsimp [L]; nlinarith only [R₁,sq_nonneg ((R:ℝ)-1)]
    have t₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr L₁.le)
    have cap : fourthMoment P ≤ m := clipped_fourth law supp four
    let a := L+2*t
    let b := -2*L*t-t^2
    have major : ∀ᵐ x ∂(P:Measure ℝ), x^6 ≤ a*x^4+b*x^2+L*t^2 := by
      filter_upwards [supp] with x hx
      have xs := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at xs
      dsimp only [a,b]
      nlinarith only [mul_nonneg (show 0 ≤ L-x^2 from sub_nonneg.mpr xs) (sq_nonneg (x^2-t))]
    have ia := h4.const_mul a
    have ib := law.integrable_sq.const_mul b
    have bound := integral_mono_ae h6 ((ia.fun_add ib).fun_add (integrable_const (L*t^2))) major
    rw [integral_add (ia.fun_add ib) (integrable_const _),integral_add ia ib,
      integral_const_mul, integral_const_mul,law.second_moment_one,integral_const,
      probReal_univ,one_smul,mul_one] at bound
    change sixthMoment P ≤ a*fourthMoment P+b+L*t^2 at bound
    have relaxed := mul_le_mul_of_nonneg_left cap (show 0 ≤ a by dsimp [a]; linarith only [L₁,t₀])
    push_cast
    change sixthMoment P ≤ L*m-(L-m)^2/(L-1)
    refine (bound.trans (add_le_add (add_le_add relaxed le_rfl) le_rfl)).trans_eq ?_
    dsimp only [a,b,t]
    field_simp [sub_ne_zero.mpr L₁.ne']; ring
  · have R₁ : (R:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt large
    have capped : ∀ᵐ x ∂(P:Measure ℝ), x^6 ≤ 1 := by
      filter_upwards [supp] with x hx
      have h := pow_le_pow_left₀ (abs_nonneg x) (hx.trans R₁) 6
      simpa only [one_pow,pow_abs,abs_of_nonneg (show 0 ≤ x^6 by positivity)] using h
    simpa [sixthMoment] using integral_mono_ae h6 (integrable_const 1) capped

end Sharp.LowFrequency
