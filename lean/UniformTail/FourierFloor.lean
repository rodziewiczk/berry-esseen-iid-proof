module

public import integration.FourierConservationPrice

/-! The three low-frequency prices decrease with sample size. At a fixed
moment enclosure one can therefore evaluate them at N and use the same
two coefficients in the conservation polynomial for every n ≥ N. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.LowFrequency
namespace Sharp.UniformTail

theorem root_lower_mono : Monotone RationalRoot.lower := by
  intro x y h
  unfold RationalRoot.lower RationalRoot.ticks
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sqrt_le_sqrt (Nat.floor_mono
    (mul_le_mul_of_nonneg_right h (sq_nonneg (RationalRoot.scale:ℚ))))) (by positivity)

theorem root_upper_mono : Monotone RationalRoot.upper := by
  intro x y h
  exact add_le_add (root_lower_mono h) le_rfl

def fourierFloorCheck (R M lo hi : ℚ) : Bool :=
  decide (0 ≤ fourthPrice M lo ∧ 0 ≤ fifthPrice R M lo hi ∧ 0 ≤ hi ∧
    0 ≤ taylorError R M hi ∧ 0 < cellDamping R M)

theorem prices_at_floor {N n : ℕ} (hN : 2 < N) (hn : N ≤ n)
    {R M lo hi : ℚ} (safe : fourierFloorCheck R M lo hi) :
    let p := pricesAt n R M lo hi
    let q := pricesAt N R M lo hi
    p.constant ≤ q.constant ∧ p.slope ≤ q.slope ∧ 0 ≤ p.remainder ∧ p.remainder ≤ q.remainder := by
  obtain ⟨A,Z,g,E,damp⟩ := of_decide_eq_true safe
  have large : (2:ℚ) < N := by exact_mod_cast hN
  have ord : (N:ℚ) ≤ n := by exact_mod_cast hn
  have pN : (0:ℚ) < N := by linarith
  have pn : (0:ℚ) < n := pN.trans_le ord
  have dN : (0:ℚ) < N-1 := by linarith
  have dn : (0:ℚ) < n-1 := by linarith
  have ratio : (n:ℚ)/(n-1) ≤ (N:ℚ)/(N-1) :=
    (div_le_div_iff₀ dn dN).mpr (by nlinarith only [ord])
  have rn : (0:ℚ) ≤ (n:ℚ)/(n-1) := (div_pos pn dn).le
  have factor := mul_le_mul ratio (root_upper_mono ratio) (RationalRoot.brackets rn).2.2.1.le (rn.trans ratio)
  have I : 0 ≤ RationalRoot.upper (11/7) := (RationalRoot.brackets (by norm_num : (0:ℚ) ≤ 11/7)).2.2.1.le
  have main := mul_le_mul_of_nonneg_right factor (mul_nonneg I (add_nonneg Z (div_nonneg (mul_nonneg A g) (by norm_num : (0:ℚ) ≤ 2))))
  have slope := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right factor I) A
  have alpha : ((N:ℚ)-1)/(2*N) ≤ ((n:ℚ)-1)/(2*n) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [ord])
  have apos : 0 < ((N:ℚ)-1)/(2*N) := div_pos dN (by positivity)
  have rate : cellDamping R M*(1-2/(N:ℚ)) ≤ cellDamping R M*(1-2/(n:ℚ)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) pN ord) 1) damp.le
  have rpos : 0 < cellDamping R M*(1-2/(N:ℚ)) :=
    mul_pos damp (sub_pos.mpr ((div_lt_one pN).mpr large))
  let B := leadingNorm (fourthPrice M lo) (fifthPrice R M lo hi)+cutoff^2*taylorError R M hi
  have ea := div_le_div_of_nonneg_left E (by positivity : 0 < 2*(((N:ℚ)-1)/(2*N))^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ apos.le alpha 2) (by norm_num))
  have eb := div_le_div_of_nonneg_left (sq_nonneg B) (by positivity : 0 < 2*(cellDamping R M*(1-2/(N:ℚ)))^3)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rpos.le rate 3) (by norm_num))
  have a0 := apos.trans_le alpha
  have r0 := rpos.trans_le rate
  exact ⟨add_le_add main le_rfl,add_le_add slope le_rfl,
    add_nonneg (div_nonneg E (by positivity)) (div_nonneg (sq_nonneg B) (by positivity)),add_le_add ea eb⟩

/-- Use a tail estimate at the actual index with low-frequency prices
computed just once at N. This is the affine function used at every corner. -/
theorem conservation_fourier {N n : ℕ} (hN : 2 < N) (hn : N ≤ n)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {R M lo hi high : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Icc (lo:ℝ) hi) (rad : hi < R)
    (guard : 0 < 1-(min M (R^2)+3)/12*cutoff^2) (safe : fourierFloorCheck R M lo hi)
    (root : 0 < RationalRoot.lower (N:ℚ))
    (tail : Real.sqrt n*highIntegralAt n P ≤ (high:ℝ)) :
    let q := pricesAt N R M lo hi
    |fourierRemainderE P n H| ≤ (q.offsetAt N high:ℝ)+(q.phaseSlope:ℝ)*|H| := by
  intro q
  let p := pricesAt n R M lo hi
  obtain ⟨const,slope,nonneg,rem⟩ := prices_at_floor hN hn safe
  have roots := root_lower_mono (by exact_mod_cast hn : (N:ℚ) ≤ n)
  have last := div_le_div₀ (nonneg.trans rem) rem root roots
  have offset : p.offsetAt n high ≤ q.offsetAt N high := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add const le_rfl) last) (by norm_num : (0:ℚ) ≤ 212/333)
  have phase : p.phaseSlope ≤ q.phaseSlope := mul_le_mul_of_nonneg_left slope (by norm_num : (0:ℚ) ≤ 212/333)
  exact (conservation_price_at (hN.trans_le hn) law H supp four lo₀ skew rad guard tail).trans
    (add_le_add ((Rat.cast_le (K:=ℝ)).mpr offset)
      (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr phase) (abs_nonneg H)))

end Sharp.UniformTail
#print axioms Sharp.UniformTail.conservation_fourier
