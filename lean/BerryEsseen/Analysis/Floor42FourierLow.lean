module

public import BerryEsseen.Analysis.Floor42FourierArithmetic

/-! # Radius-sensitive low-frequency price for the floor-42 acquisition

The signed fifth moment is bounded simultaneously by its absolute moment
and the two Pearson envelopes. This retains the small error of nearly
symmetric moment cells when the Fourier coefficient is formed. -/

@[expose] public section
open MeasureTheory
namespace BerryEsseen.Floor42Fourier

def radius : ℚ := 96/25
def lowA (M : ℚ) := max 2 (M-3)/24

def pearsonSix (M g : ℚ) : ℚ :=
  if M ≤ 5 then
    if 0 ≤ 10-2*M-12*g+3*g^2 then 6*(M-1)+(10-2*M)*g-6*g^2+g^3
    else 6*(M-1)+(10-2*M)^2/(4*(6-g))
  else 6*(M-1)+(2*M-10)^2/24

def pearsonRadius (M g : ℚ) : ℚ :=
  let R := max radius (2*g)
  let a := if M ≤ 5 then 10-2*M else 2*M-10
  let b := if M ≤ 5 then R-g else R
  let t := min g (a/(2*b))
  R*(M-1)+a*t-b*t^2

def lowZ (M g eta : ℚ) : ℚ := min (eta+10*g) (min (pearsonSix M g) (pearsonRadius M g)) /120

def slope (M g : ℚ) : ℚ := (16/25)*((2599/2000)*lowA M+251*g^2/4800)

def intercept (M g eta high : ℚ) : ℚ :=
  let A := lowA M
  let Z := lowZ M g eta
  let L := (2599/2000)*Z+(2599/4000)*A*g+251*g^3/17280
  let E := radius*eta/720+g^2/72+(1/2+g^2/144)^3/5
  let B := A+Z/2+E/4
  let b := (45-M)*(1-2/42)/96
  (16/25)*(L+high+(E/(2*(41/84)^2)+B^2/(2*b^3))/rootLo 42)

theorem cast_lowZ (M g eta : ℚ) :
    (lowZ M g eta:ℝ) =
      min ((eta:ℝ)+10*g) (min (pearsonZ0 M g) (pearsonZr radius M g)) /120 := by
  unfold lowZ pearsonSix pearsonRadius pearsonZ0 pearsonZr pearsonUpperCubic
  by_cases h : M ≤ 5
  · have h' : (M:ℝ) ≤ 5 := by exact_mod_cast h
    by_cases hc : 0 ≤ 10-2*M-12*g+3*g^2
    · have hc' : 0 ≤ 10-2*(M:ℝ)-12*g+3*(g:ℝ)^2 := by exact_mod_cast hc
      simp [h,h',hc,hc']
    · have hc' : ¬ 0 ≤ 10-2*(M:ℝ)-12*g+3*(g:ℝ)^2 := by exact_mod_cast hc
      simp [h,h',hc,hc']
  · have h' : ¬ (M:ℝ) ≤ 5 := by exact_mod_cast h
    simp [h,h']

theorem lowLambda_floor : lowLambda 42 ≤ 2599/2000 := by
  unfold lowLambda
  have hpow : (((42:ℝ)/(42-1))^((3:ℝ)/2))^2 = ((42:ℝ)/(42-1))^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (by norm_num)]
    norm_num
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),hpow]
  linarith only [Real.pi_lt_d6]

theorem low_prices {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {M g eta : ℚ} (hR : ∀ᵐ x ∂(P : MeasureTheory.Measure ℝ), |x| ≤ (radius:ℝ))
    (hM : fourthMoment P ≤ M) (hg : |thirdSignedMoment P| ≤ g)
    (hg' : g ≤ 37/20) (h5 : fifthAbsoluteMoment P ≤ eta) :
    |fourierCoeffA P| ≤ (lowA M:ℝ) ∧ |fourierCoeffZ P| ≤ (lowZ M g eta:ℝ) ∧
      sixthMoment P ≤ (radius:ℝ)*eta := by
  obtain ⟨hz,ha,h6⟩ := hP.one_hundred_twenty_abs_fourierCoeffZ_le_triangle hR
    (by norm_num [radius]) hM h5 hg (by
      have : (g:ℝ) ≤ 37/20 := by simpa using (Rat.cast_le (K:=ℝ)).2 hg'
      linarith)
  exact ⟨by simpa [lowA] using ha,by rw [cast_lowZ]; linarith only [hz],h6⟩

end BerryEsseen.Floor42Fourier
