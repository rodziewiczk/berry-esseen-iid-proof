module

public import integration.FourierWholeTail

/-! The two coefficients actually used in the conservation polynomial.
The low and high integrals refer to one law and the same raw threshold. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp

def LowFrequency.IntegralPrices.offsetAt (p : LowFrequency.IntegralPrices) (n : ℕ) (high : ℚ) : ℚ :=
  (212/333)*(p.constant+high+p.remainder/RationalRoot.lower n)

def LowFrequency.IntegralPrices.phaseSlope (p : LowFrequency.IntegralPrices) : ℚ :=
  (212/333)*p.slope

theorem HighFrequency.initial_price_at {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M : ℚ} (four : fourthMoment P ≤ (M:ℝ)) :
    Real.sqrt n*LowFrequency.highIntegralAt n P ≤ (unconditionalAt n (up M 40):ℝ) :=
  (initial_pair law h4 four).whole_price_at hn law h4
    (four.trans (by exact_mod_cast le_up M (by decide : 0 < 40)))

theorem HighFrequency.refined_price_at {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M L R : ℚ}
    (four : fourthMoment P ≤ (M:ℝ)) (l : 0 < L) (r : 0 < R)
    (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(L:ℝ) ∨ (R:ℝ) ≤ x)
    {band : RationalRange} (mass : band.Contains ((P:Measure ℝ).real (Ioi 0)))
    (interior : 0 < band.bernoulliVariance.lo) :
    let v := band.bernoulliVariance.lo
    Real.sqrt n*LowFrequency.highIntegralAt n P ≤
      ((min (unconditionalAt n (up M 40)) (wholePeriodsAt n (2*v) (1/v) (L+R) M):ℚ):ℝ) := by
  intro v
  rw [Rat.cast_min]
  exact le_min (initial_price_at hn law h4 four) ((gap_pair law l r gap mass interior).whole_price_at hn law h4 four)

theorem LowFrequency.conservation_price_at {n : ℕ} (hn : 2 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {R M lo hi high : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Icc (lo:ℝ) hi) (rad : hi < R)
    (guard : 0 < 1-(min M (R^2)+3)/12*cutoff^2)
    (tail : Real.sqrt n*highIntegralAt n P ≤ (high:ℝ)) :
    let p := pricesAt n R M lo hi
    |fourierRemainderE P n H| ≤ (p.offsetAt n high:ℝ)+(p.phaseSlope:ℝ)*|H| := by
  intro p
  obtain ⟨pos,low⟩ := cell_integral_estimate_at hn law H supp four lo₀ skew rad guard
  have bracket := RationalRoot.brackets (x:=(n:ℚ)) (by positivity)
  have root₀ : (0:ℚ) < RationalRoot.lower n := by
    by_contra! zero
    have same := le_antisymm zero bracket.1
    have below := bracket.2.2.2
    rw [RationalRoot.upper, same] at below
    have above : (2:ℚ) < n := by exact_mod_cast hn
    norm_num [RationalRoot.scale] at below
    linarith only [above,below]
  have realRoot : (0:ℝ) < RationalRoot.lower n := by exact_mod_cast root₀
  have root : (RationalRoot.lower n:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt realRoot.le (by positivity)).mpr (by exact_mod_cast bracket.2.1)
  have residue := div_le_div_of_nonneg_left (by exact_mod_cast pos : (0:ℝ) ≤ p.remainder) realRoot root
  have joint : Real.sqrt n*(lowIntegralAt n P H+highIntegralAt n P) ≤
      (p.constant:ℝ)+(high:ℝ)+(p.remainder:ℝ)/(RationalRoot.lower n:ℝ)+(p.slope:ℝ)*|H| := by
    change Real.sqrt n*lowIntegralAt n P H ≤ (p.constant:ℝ)+(p.slope:ℝ)*|H|+(p.remainder:ℝ)/Real.sqrt n at low
    rw [mul_add]; linarith only [low,tail,residue]
  have split := split_remainder_at (n:=n) (by omega) law H
  rw [show 2*Real.sqrt n/Real.pi = (2/Real.pi)*Real.sqrt n by ring,mul_assoc] at split
  have scalar : (2/Real.pi) ≤ 212/333 := (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_d20])
  have nonneg : 0 ≤ Real.sqrt n*(lowIntegralAt n P H+highIntegralAt n P) :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans split) (by positivity : 0 < 2/Real.pi)
  apply split.trans ((mul_le_mul_of_nonneg_right scalar nonneg).trans
    ((mul_le_mul_of_nonneg_left joint (by norm_num : (0:ℝ) ≤ 212/333)).trans_eq _))
  dsimp only [IntegralPrices.offsetAt,IntegralPrices.phaseSlope]; push_cast; ring

def LowFrequency.IntegralPrices.offset (p : LowFrequency.IntegralPrices) (high : ℚ) : ℚ := p.offsetAt 15 high

theorem HighFrequency.initial_price {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M : ℚ} (four : fourthMoment P ≤ (M:ℝ)) :
    Real.sqrt 15*LowFrequency.highIntegral P ≤ (unconditional (up M 40):ℝ) :=
  HighFrequency.initial_price_at (n:=15) (by decide) law h4 four

theorem HighFrequency.refined_price {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M L R : ℚ}
    (four : fourthMoment P ≤ (M:ℝ)) (l : 0 < L) (r : 0 < R)
    (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(L:ℝ) ∨ (R:ℝ) ≤ x)
    {band : RationalRange} (mass : band.Contains ((P:Measure ℝ).real (Ioi 0)))
    (interior : 0 < band.bernoulliVariance.lo) :
    let v := band.bernoulliVariance.lo
    Real.sqrt 15*LowFrequency.highIntegral P ≤
      ((min (unconditional (up M 40)) (wholePeriods (2*v) (1/v) (L+R) M):ℚ):ℝ) :=
  HighFrequency.refined_price_at (n:=15) (by decide) law h4 four l r gap mass interior

theorem LowFrequency.conservation_price {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {R M lo hi high : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Icc (lo:ℝ) hi) (rad : hi < R)
    (guard : 0 < 1-(min M (R^2)+3)/12*cutoff^2)
    (tail : Real.sqrt 15*highIntegral P ≤ (high:ℝ)) :
    let p := prices R M lo hi
    |fourierRemainderE P 15 H| ≤ (p.offset high:ℝ)+(p.phaseSlope:ℝ)*|H| :=
  LowFrequency.conservation_price_at (n:=15) (by decide) law H supp four lo₀ skew rad guard tail

end Sharp
