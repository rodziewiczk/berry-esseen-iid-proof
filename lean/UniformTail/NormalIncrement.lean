module

public import UniformTail.GaussianAverage
public import UniformTail.NormalizedMass
public import Sharp.GaussianChord

/-! Scale the normal increment by the mass of its reference jump.
The identity is stated after multiplying by the phase, so it also
covers a zero phase without dividing by zero. -/

@[expose] public section
noncomputable section
open Real BerryEsseen ProbabilityTheory MeasureTheory
namespace Sharp.UniformTail

def gaussianIncrement (T d u : ℝ) :=
  gaussianCDF ((d+u)/Real.sqrt T) - gaussianCDF (d/Real.sqrt T)

theorem increment_integral {T : ℝ} (hT : 0 < T) (d u : ℝ) :
    gaussianIncrement T d u =
      u/Real.sqrt T * (1/Real.sqrt (2*Real.pi)) * kernelMean T d u := by
  let scale := Real.sqrt T
  have pos : 0 < scale := Real.sqrt_pos.mpr hT
  have sq : scale^2 = T := Real.sq_sqrt hT.le
  let F (t : ℝ) := gaussianCDF ((d+t*u)/scale)
  let A := u/scale*(1/Real.sqrt (2*Real.pi))
  have derivative (t : ℝ) : HasDerivAt F (A*exp (exponent T d u t)) t := by
    have dt := (((hasDerivAt_id t).mul_const u).const_add d).div_const scale
    apply ((gaussian_cdf_derivative _).comp t dt).congr_deriv
    rw [gaussianPDFReal_std_eq,gaussianPDFReal_zero_eq]
    dsimp [A,exponent]
    rw [div_pow,sq]
    ring_nf
  have cont : Continuous (fun t => A*exp (exponent T d u t)) := by unfold exponent; fun_prop
  have exactIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun t _ => derivative t) (cont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at exactIntegral
  simpa only [gaussianIncrement,F,kernelMean,A,scale,one_mul,zero_mul,add_zero] using exactIntegral.symm

def relativeDensity (n k : ℕ) (p w d u : ℝ) : ℝ :=
  let r := (k:ℝ)/n
  Real.sqrt (r*(1-r)/w) * exp ((n:ℝ)*entropy r p-logCorrection n k) * kernelMean (n*w) d u

/-- Average density in units of one binomial mass. The displacement is
shared by the physical threshold and the reference threshold. -/
theorem increment_per_mass {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {p w : ℝ} (hp : 0 < p) (hpp : p < 1) (hw : 0 < w) (d u : ℝ) :
    gaussianIncrement ((n:ℝ)*w) d u / binomialMass n k p =
      u*relativeDensity n k p w d u := by
  let r := (k:ℝ)/n
  have N : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have rpos : 0 < r := div_pos K N
  have rlt : r < 1 := (div_lt_one N).mpr (by exact_mod_cast hkn)
  have v := mul_pos rpos (sub_pos.mpr rlt)
  have nCr := Nat.cast_pos (α:=ℝ).mpr (Nat.choose_pos hkn.le)
  have q := sub_pos.mpr hpp
  have mass : 0 < binomialMass n k p := by unfold binomialMass; positivity
  let z := (n:ℝ)*entropy r p-logCorrection n k
  have norm := normalized_mass hk hkn hp hpp
  change Real.sqrt n*binomialMass n k p =
    (1/Real.sqrt (2*Real.pi))/Real.sqrt (r*(1-r))*exp (-(n:ℝ)*entropy r p+logCorrection n k) at norm
  rw [show -(n:ℝ)*entropy r p+logCorrection n k = -z by dsimp [z];ring, exp_neg] at norm
  have scaled : Real.sqrt n*binomialMass n k p*Real.sqrt (r*(1-r))*exp z = 1/Real.sqrt (2*Real.pi) := by
    rw [norm]
    field_simp [(Real.sqrt_pos.mpr v).ne', (exp_pos z).ne']
  rw [increment_integral (mul_pos N hw),Real.sqrt_mul N.le,← scaled]
  change _ = u*(Real.sqrt (r*(1-r)/w)*exp z*kernelMean (n*w) d u)
  rw [Real.sqrt_div v.le]
  field_simp [mass.ne',(Real.sqrt_pos.mpr N).ne',(Real.sqrt_pos.mpr hw).ne']

end Sharp.UniformTail
#print axioms Sharp.UniformTail.increment_per_mass
