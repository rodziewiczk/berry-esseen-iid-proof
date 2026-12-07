module

public import BerryEsseen.Analysis.InitialBoxFourier
public import BerryEsseen.Certificates.FourierAndPearsonCerts

/-! # Rational bounds on the separated-pair Fourier integral

Use the event that two independent observations differ by at least one half.
This gives appreciable event mass even before the support has a central gap.
The refined initial half-period estimate retains its rational tail factor.
Every transcendental operation at the chosen index floor has a rational upper
bound, so a whole moment cell can subsequently be priced with arithmetic. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

def acquisitionExpPrice (x : ℝ) : ℝ := 1 / (1+x/32)^32

private theorem exp_price {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ acquisitionExpPrice x := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    (1+x/32)^32 ≤ (Real.exp (x/32))^32 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x/32)]) 32
    _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

def acquisitionSqrtLo (N : ℕ) : ℝ := (Nat.sqrt (10000*N) : ℝ)/100
def acquisitionSqrtHi (N : ℕ) : ℝ := acquisitionSqrtLo N + 1/100

theorem acquisitionSqrt_bounds (N : ℕ) :
    acquisitionSqrtLo N ≤ Real.sqrt N ∧ Real.sqrt N ≤ acquisitionSqrtHi N := by
  have hl : ((Nat.sqrt (10000*N) : ℕ) : ℝ)^2 ≤ 10000*(N:ℝ) := by
    exact_mod_cast Nat.sqrt_le' (10000*N)
  have hu : 10000*(N:ℝ) < (((Nat.sqrt (10000*N) : ℕ) : ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (10000*N)
  unfold acquisitionSqrtHi acquisitionSqrtLo
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith only [hl]),
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hu]⟩⟩

theorem acquisitionSqrtLo_pos {N : ℕ} (hN : 43 ≤ N) : 0 < acquisitionSqrtLo N := by
  have h : 1 ≤ Nat.sqrt (10000*N) := Nat.le_sqrt'.mpr (by omega)
  unfold acquisitionSqrtLo
  positivity

private theorem series_bounds : highSeriesS3 ≤ 1203/1000 ∧ highSeriesS5 (1/4) ≤ 429/100 := by
  have hset : Finset.Icc (1 : ℕ) 20 =
      {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20} := by decide
  norm_num [highSeriesS3,highSeriesS5,hset]

def acquisitionPairMass (M : ℝ) : ℝ := separatedPairMassLower M (1/2)

/-- The six terms on the right correspond, in order, to the six parts of the
high-frequency integral. Square-root and exponential bounds are one-sided. -/
def acquisitionHighPrice (N : ℕ) (M : ℝ) : ℝ :=
  let a := acquisitionPairMass M
  let s := acquisitionSqrtHi N
  let h := highCoreSineSlope (1/4)
  let k := highHalfPeriodKappa a (1/2) * highCutoffB^2
  2*s*acquisitionExpPrice ((N:ℝ)*highChordCq M)*highTailRationalL ((N:ℝ)*highChordSlope M/4) +
  (2/a)/(4*(111/20)*h*(7/(M+11))) * (1203/1000 + 3*(429/100)/((N:ℝ)*a*h^2)) +
  (2/a)*s/(2*(157/50)^2)*acquisitionExpPrice ((N:ℝ)*a*h^2*(1/4)^2) +
  s*acquisitionExpPrice ((N:ℝ)*k)*highTailRationalL ((N:ℝ)*k)/(2*highCutoffB^2) +
  s/(2*highCutoffB^2)*acquisitionExpPrice ((N:ℝ)*a*(23/48)^2) +
  s*acquisitionExpPrice ((N:ℝ)/8)*(2*highTailRationalL ((N:ℝ)/8)+9/4/3)

theorem acquisitionPairMass_ge_sixth {M : ℝ} (h1 : 1 ≤ M) (h6 : M ≤ 6) :
    1/6 ≤ acquisitionPairMass M := by
  unfold acquisitionPairMass separatedPairMassLower
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem sqrt_mass_lower {M : ℝ} (hM : 1 ≤ M) :
    7/(M+11) ≤ Real.sqrt (acquisitionPairMass M) := by
  apply Real.le_sqrt_of_sq_le
  unfold acquisitionPairMass separatedPairMassLower
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
  nlinarith only [sq_nonneg (M-5)]

private theorem high_core_price {M : ℝ} (hM : 1 ≤ M) (N : ℕ) :
    highTerm2 (acquisitionPairMass M) (1/4) (2/acquisitionPairMass M) N ≤
      (2/acquisitionPairMass M)/(4*(111/20)*highCoreSineSlope (1/4)*(7/(M+11))) *
      (1203/1000 + 3*(429/100)/((N:ℝ)*acquisitionPairMass M*(highCoreSineSlope (1/4))^2)) := by
  have ha : 0 < acquisitionPairMass M := by
    unfold acquisitionPairMass separatedPairMassLower
    exact div_pos (by norm_num) (by linarith)
  have hp : (111/20:ℝ) ≤ Real.pi ^ ((3:ℝ)/2) := by
    rw [pi_rpow_three_halves]
    have hpi : (157/50:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hh := mul_le_mul hpi certFourierConstSqrtPi_lower.le
      (by norm_num : (0:ℝ) ≤ 4431/2500) Real.pi_pos.le
    linarith
  have hh : 0 < highCoreSineSlope (1/4) := by norm_num [highCoreSineSlope]
  have hr : (0:ℝ) < 7/(M+11) := div_pos (by norm_num) (by linarith)
  have hd : 4*(111/20)*highCoreSineSlope (1/4)*(7/(M+11)) ≤
      4*Real.pi^((3:ℝ)/2)*highCoreSineSlope (1/4)*Real.sqrt (acquisitionPairMass M) := by
    gcongr
    exact sqrt_mass_lower hM
  have hs := highSeriesS5_pos (r := (1/4:ℝ)) le_rfl
  obtain ⟨h3,h5⟩ := series_bounds
  unfold highTerm2
  dsimp only
  apply mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hd) _ (by positivity [highSeriesS3_pos]) (by positivity)
  exact add_le_add h3 (div_le_div_of_nonneg_right (by linarith only [h5]) (by positivity))

theorem highRefinedSum_le_acquisitionHighPrice {N : ℕ} (hN : 43 ≤ N) {M : ℝ}
    (hM : 1 ≤ M) (h6 : M ≤ 6) :
    highRefinedSum M (acquisitionPairMass M) (1/2) (1/4) (2/acquisitionPairMass M) N ≤
      acquisitionHighPrice N M := by
  let a := acquisitionPairMass M
  let s := acquisitionSqrtHi N
  let h := highCoreSineSlope (1/4)
  let k := highHalfPeriodKappa a (1/2) * highCutoffB^2
  have ha : 0 < a := (by norm_num : (0:ℝ) < 1/6).trans_le (acquisitionPairMass_ge_sixth hM h6)
  have hh : 0 < h := by norm_num [h,highCoreSineSlope]
  have hk : 0 ≤ k := by
    dsimp [k,highHalfPeriodKappa,highCutoffB]
    positivity
  have hs := (acquisitionSqrt_bounds N).2
  have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hs
  have hNN : 0 ≤ (N:ℝ) := by positivity
  have hc : 0 ≤ highChordCq M := by unfold highChordCq; linarith
  have hslope : 0 < highChordSlope M := by unfold highChordSlope; linarith
  have hu₁ : highTerm1Opt M N ≤ 2*s*acquisitionExpPrice ((N:ℝ)*highChordCq M)*
      highTailRationalL ((N:ℝ)*highChordSlope M/4) := by
    unfold highTerm1Opt
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by dsimp [s]; linarith) (exp_price (mul_nonneg hNN hc)) (Real.exp_pos _).le
        (by positivity)) (highTailRationalL_pos (by positivity)).le
  have hπ : ((157/50:ℝ)^2) ≤ Real.pi^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d6]) 2
  have hu₃ : highTerm3 a (1/4) (2/a) N ≤ (2/a)*s/(2*(157/50)^2)*
      acquisitionExpPrice ((N:ℝ)*a*h^2*(1/4)^2) := by
    unfold highTerm3
    dsimp only
    simp only [neg_mul]
    apply mul_le_mul _ (exp_price (by positivity)) (Real.exp_pos _).le (by positivity)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))
      (by norm_num) (by linarith only [hπ])
  have hu₄ : highTerm4Opt a (1/2) N ≤
      s*acquisitionExpPrice ((N:ℝ)*k)*highTailRationalL ((N:ℝ)*k)/(2*highCutoffB^2) := by
    unfold highTerm4Opt
    dsimp only
    rw [show -(N:ℝ)*highHalfPeriodKappa a (1/2)*highCutoffB^2 = -((N:ℝ)*k) by dsimp [k]; ring,
      show (N:ℝ)*highHalfPeriodKappa a (1/2)*highCutoffB^2 = (N:ℝ)*k by dsimp [k]; ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hs (exp_price (by positivity)) (Real.exp_pos _).le hs0)
        (highTailRationalL_pos (by positivity)).le) (by positivity)
  have hu₅ : highTerm5 a N ≤ s/(2*highCutoffB^2)*acquisitionExpPrice ((N:ℝ)*a*(23/48)^2) := by
    unfold highTerm5
    simp only [neg_mul]
    exact mul_le_mul (div_le_div_of_nonneg_right hs (by positivity)) (exp_price (by positivity))
      (Real.exp_pos _).le (by positivity)
  have hu₆ : highTerm6 M N ≤ s*acquisitionExpPrice ((N:ℝ)/8)*
      (2*highTailRationalL ((N:ℝ)/8)+9/4/3) := by
    have sq5 : Real.sqrt (M-1) ≤ 9/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have hp := highTailRationalL_pos (by positivity : (0:ℝ) ≤ (N:ℝ)/8)
    unfold highTerm6
    rw [neg_div]
    apply mul_le_mul (mul_le_mul hs (exp_price (by positivity)) (Real.exp_pos _).le hs0) _
      (by positivity) _
    · linarith
    · exact mul_nonneg hs0 ((Real.exp_pos _).le.trans (exp_price (by positivity)))
  have ht₁ : (if 0 < highChordSlope M then min (highTerm1 M N) (highTerm1Opt M N)
      else highTerm1 M N) ≤ highTerm1Opt M N := by simp [hslope]
  unfold highRefinedSum acquisitionHighPrice
  dsimp only
  linarith only [ht₁.trans hu₁,high_core_price hM N,hu₃,(min_le_right (highTerm4 a (1/2) N) _).trans hu₄,hu₅,hu₆]

end BerryEsseen
