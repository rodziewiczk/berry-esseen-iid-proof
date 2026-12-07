module

public import UniformTail.Displacement
public import Sharp.CountLeafPrices

/-! The Bernoulli variance v and the physical variance w differ by the two
conditional noise amounts divided by n. The Gaussian comparison is made
at the reference jump d = k - np, before adding the phase u. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

def varianceFloor (d : CountDomain) := varianceMin d.probability.lo d.probability.hi

def varianceCeiling (N : ℕ) (d : CountDomain) : ℚ :=
  varianceMax d.probability.lo d.probability.hi + d.noise/N

def normalPrice (d : CountDomain) (phase : RationalRange) : ℚ :=
  let v := varianceFloor d
  (39895/100000)*max 0 (displacement d phase).hi/(2*v*RationalRoot.lower v)

theorem physical_variances {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {d : CountDomain} {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    (box : d.Realizes n P H) :
    let v := p P*(1-p P)
    let w := totalVariance P
    let L := lowerAmountAt n P
    let U := upperAmountAt n P
    0 ≤ L ∧ 0 ≤ U ∧ L+U ≤ (d.noise:ℝ) ∧ (varianceFloor d:ℝ) ≤ v ∧
      v ≤ w ∧ w ≤ (varianceCeiling N d:ℝ) ∧ w-v = (L+U)/n := by
  intro v w L U
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have interior := law.real_positive_weight_mem_Ioo
  change p P ∈ Ioo (0:ℝ) 1 at interior
  have left : 0 ≤ L := mul_nonneg (mul_nonneg npos.le (sub_nonneg.mpr interior.2.le))
    (integral_nonneg (fun x => sq_nonneg x))
  have right : 0 ≤ U := mul_nonneg (mul_nonneg npos.le interior.1.le)
    (integral_nonneg (fun x => sq_nonneg x))
  have eq : (n:ℝ)*(w-v) = L+U := by dsimp [w,v,L,U,totalVariance,lowerAmountAt,upperAmountAt]; ring
  have cap := box.total
  change (n:ℝ)*(w-v) ≤ (d.noise:ℝ) at cap
  rw [eq] at cap
  have identity : w-v = (L+U)/n := (eq_div_iff npos.ne').mpr (by linarith only [eq])
  have excess : 0 ≤ w-v := identity ▸ div_nonneg (add_nonneg left right) npos.le
  have bound : (L+U)/(n:ℝ) ≤ (d.noise:ℝ)/N :=
    div_le_div₀ ((add_nonneg left right).trans cap) cap Npos (by exact_mod_cast hn)
  have top := varianceMax_sound box.mass
  change v ≤ _ at top
  refine ⟨left,right,cap,varianceMin_sound box.mass,sub_nonneg.mp excess,?_,identity⟩
  change w ≤ ((varianceMax d.probability.lo d.probability.hi + d.noise/N:ℚ):ℝ)
  push_cast
  linarith only [top,identity,bound]

theorem gaussian_transport {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {d : CountDomain} {phase : RationalRange} {P : ProbabilityMeasure ℝ} {H δ : ℝ}
    (law : StandardizedLaw P) (box : d.Realizes n P H) (off : (displacement d phase).Contains δ)
    (vpos : 0 < varianceFloor d) (rpos : 0 < RationalRoot.lower (varianceFloor d)) :
    let v := p P*(1-p P)
    let w := totalVariance P
    Real.sqrt n*(gaussianCDF (δ/Real.sqrt (n*v))-gaussianCDF (δ/Real.sqrt (n*w))) ≤
      (normalPrice d phase:ℝ)*((lowerAmountAt n P+upperAmountAt n P)/n) := by
  intro v w
  have mn : (0:ℝ) < varianceFloor d := by exact_mod_cast vpos
  have rt : (0:ℝ) < RationalRoot.lower (varianceFloor d) := by exact_mod_cast rpos
  obtain ⟨_,_,_,lo,order,_,eq⟩ := physical_variances hN hn law box
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  rw [← eq]
  apply gaussian_variance_loss npos (mn.trans_le lo) order
  intro t ht
  apply (varianceSlope_upper mn (lo.trans ht.1) off.2).trans
  change _ ≤ (((39895/100000)*max 0 (displacement d phase).hi/
    (2*varianceFloor d*RationalRoot.lower (varianceFloor d)):ℚ):ℝ)
  push_cast
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) rt)
  exact mul_le_mul_of_nonneg_left (RationalRoot.real_bounds vpos.le).1 (by positivity)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.gaussian_transport
