module

public import UniformTail.NormalIncrement
public import UniformTail.VarianceError

/-! Cancel the leading Gaussian exponent against the binomial entropy.
The lower bound uses the mean-square phase, the upper uses its midpoint. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.UniformTail

theorem density_exponents {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {p w u E V : ℝ} (hw : 0 < w) (hV : 0 < V)
    (floorVar : V ≤ ((k:ℝ)/n)*(1-(k:ℝ)/n))
    (error : |(n:ℝ)^2*entropy ((k:ℝ)/n) p-((k:ℝ)-(n:ℝ)*p)^2/(2*w)| ≤ E)
    (central : ∀ t ∈ Icc (0:ℝ) 1, ((k:ℝ)-(n:ℝ)*p+t*u)^2 ≤ (n:ℝ)*w) :
    let d := (k:ℝ)-(n:ℝ)*p
    let r := (k:ℝ)/n
    let root := Real.sqrt (r*(1-r)/w)
    relativeDensity n k p w d u ∈ Icc
      (root * exp ((-E-u*(d+u/3)/(2*w))/n))
      (root * exp ((E+1/(12*V)-u*(d+u/4)/(2*w))/n)) := by
  intro d r root
  have N : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  let z := (n:ℝ)*entropy r p-logCorrection n k
  let a := -(d^2+d*u+u^2/3)/(2*(n:ℝ)*w)
  let b := -(d+u/2)^2/(2*(n:ℝ)*w)
  have lower : (n:ℝ)*a = -(d^2+d*u+u^2/3)/(2*w) := by dsimp [a];field_simp
  have upper : (n:ℝ)*b = -(d+u/2)^2/(2*w) := by dsimp [b];field_simp
  have corr := correction_bounds hk hkn
  have corrHi : -(n:ℝ)*logCorrection n k ≤ 1/(12*V) := corr.2.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [floorVar]))
  have err : |(n:ℝ)^2*entropy r p-d^2/(2*w)| ≤ E := error
  have simpleL : -(d^2+d*u+u^2/3)/(2*w) = -d^2/(2*w)-u*(d+u/3)/(2*w) := by ring
  have simpleR : -(d+u/2)^2/(2*w) = -d^2/(2*w)-u*(d+u/4)/(2*w) := by ring
  have zl : (-E-u*(d+u/3)/(2*w))/n ≤ z+a := by
    apply (div_le_iff₀ N).mpr
    rw [add_mul,mul_comm a _,lower,simpleL]
    dsimp only [z]
    have combined := sub_le_sub_right (add_le_add (abs_le.mp err).1 corr.1) (u*(d+u/3)/(2*w))
    convert combined using 1 <;> ring
  have zu : z+b ≤ (E+1/(12*V)-u*(d+u/4)/(2*w))/n := by
    apply (le_div_iff₀ N).mpr
    rw [add_mul,mul_comm b _,upper,simpleR]
    dsimp only [z]
    have combined := sub_le_sub_right (add_le_add (abs_le.mp err).2 corrHi) (u*(d+u/4)/(2*w))
    convert combined using 1
    ring
  have kl : exp a ≤ kernelMean ((n:ℝ)*w) d u := by
    simpa only [a,mul_assoc] using kernelMean_lower ((n:ℝ)*w) d u
  have ku : kernelMean ((n:ℝ)*w) d u ≤ exp b := by
    simpa only [b,mul_assoc] using kernelMean_upper (mul_pos N hw) central
  change _ ≤ root*exp z*kernelMean _ d u ∧ root*exp z*kernelMean _ d u ≤ _
  rw [mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact (exp_le_exp.mpr zl).trans ((exp_add z a) ▸ (mul_le_mul_of_nonneg_left kl (exp_pos z).le))
  · apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left ku (exp_pos z).le).trans ((exp_add z b) ▸ exp_le_exp.mpr zu)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.density_exponents
