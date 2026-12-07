module

public import UniformTail.PhysicalVariances
public import Sharp.ThirdMomentPrice

/-! A single pair of affine lower bounds pays for the excess third moment.
Replacing n by the floor N in the quadratic remainder makes that loss larger
for both signs. The conditional skews used here are those of the actual law. -/

@[expose] public section
noncomputable section
open Real MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

def cubeLoss (N : ℕ) (d : CountDomain) : ℚ :=
  let v := varianceFloor d
  3*(1-2*v)*d.noise/(8*N*v)

def cubeBase (N : ℕ) (d : CountDomain) (upper : Bool) : ℚ :=
  let p := if upper then 1-d.probability.hi else d.probability.lo
  3*p-3*(1-2*varianceFloor d)/2-cubeLoss N d

theorem cubic_budget {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {d : CountDomain} {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    (box : d.Realizes n P H) (good : 0 < varianceFloor d) (sep : 0 < d.separation)
    {x y : ℝ}
    (leftSkew : conditionalMoment (lowerNoise P (gap P)) d.separation 3 =
      conditionalMoment (lowerNoise P (gap P)) d.separation 2*x)
    (rightSkew : conditionalMoment (upperNoise P (gap P)) d.separation 3 =
      conditionalMoment (upperNoise P (gap P)) d.separation 2*y) :
    let v := p P*(1-p P)
    let w := totalVariance P
    let L := lowerAmountAt n P
    let U := upperAmountAt n P
    let c : ℝ := d.separation
    (L*((cubeBase N d false:ℝ)-c*x)+U*((cubeBase N d true:ℝ)+c*y))/n ≤
      (thirdAbsoluteMoment P-bernoulliMoment v)*(Real.sqrt w)^3 := by
  intro v w L U c
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have minpos : (0:ℝ) < varianceFloor d := by exact_mod_cast good
  have gapPos : 0 < c := (Rat.cast_pos (K:=ℝ)).mpr sep
  obtain ⟨hl,hu,cap,vlo,_,_,_⟩ := physical_variances hN hn law box
  have raw := physical_third_moment_charge law npos minpos vlo cap
    (conditional_skew gapPos leftSkew) (conditional_skew gapPos rightSkew)
  let a : ℝ := varianceFloor d
  have small : a ≤ 1/2 := by dsimp only [a]; nlinarith only [vlo,sq_nonneg (p P-1/2)]
  have nonneg : 0 ≤ (d.noise:ℝ) := (add_nonneg hl hu).trans cap
  have larger : 3*(1-2*a)*(d.noise:ℝ)/(8*(n:ℝ)*a) ≤ (cubeLoss N d:ℝ) := by
    change _ ≤ ((3*(1-2*varianceFloor d)*d.noise/(8*N*varianceFloor d):ℚ):ℝ)
    push_cast
    apply div_le_div_of_nonneg_left (mul_nonneg (by linarith only [small]) nonneg)
      (mul_pos (mul_pos (by norm_num) Npos) minpos)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num)) minpos.le
  let loss := 3*(1-2*a)*(d.noise:ℝ)/(8*(n:ℝ)*a)
  have left : (cubeBase N d false:ℝ)-c*x ≤ 3*p P-c*x-3*(1-2*v)/2-loss := by
    simp only [cubeBase, Bool.false_eq_true, ite_false, Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
    dsimp only [loss,a,v] at *
    linarith only [box.mass.1,vlo,larger]
  have right : (cubeBase N d true:ℝ)+c*y ≤ 3*(1-p P)+c*y-3*(1-2*v)/2-loss := by
    simp only [cubeBase,ite_true,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
    dsimp only [loss,a,v] at *
    linarith only [box.mass.2,vlo,larger]
  exact (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left left hl)
    (mul_le_mul_of_nonneg_left right hu)) npos.le).trans raw

end Sharp.UniformTail
#print axioms Sharp.UniformTail.cubic_budget
