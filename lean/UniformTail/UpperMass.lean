module

public import UniformTail.MassCertificate
public import UniformTail.DensityCell
public import Sharp.GaussianVariancePrice

/-! A measured third-moment excess gives a credit per unit of binomial
mass. Its conversion needs the opposite mass bound from the cubic prices. -/

@[expose] public section
noncomputable section
open Real Set BerryEsseen
namespace Sharp.UniformTail.MassCertificate

def upperMass (b : MassCertificate) : ℚ := (39895/100000)/RationalRoot.lower b.vmin

theorem upper_mass {b : MassCertificate} (ok : b.check)
    (root : 0 < RationalRoot.lower b.vmin) {n k : ℕ} (hn : b.floor ≤ n)
    {p : ℝ} (prob : b.probability.Contains p) (delta : b.delta.Contains ((k:ℝ)-(n:ℝ)*p)) :
    Real.sqrt n*binomialMass n k p ≤ (b.upperMass:ℝ) := by
  obtain ⟨floor,lo,hi,vpos,_,_,_,_⟩ := of_decide_eq_true ok
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (floor.trans_le hn)
  have ⟨hk,hkn,_⟩ := b.sound ok hn prob delta
  have segment := segment_all floor hn prob delta
  have interior {x : ℝ} (mem : x ∈ uIcc p ((k:ℝ)/n)) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨(show (0:ℝ) < b.frequency.lo by exact_mod_cast lo).trans_le (segment x mem).1,
      (segment x mem).2.trans_lt (by exact_mod_cast hi)⟩
  let r := (k:ℝ)/n
  obtain ⟨ξ,mem,e⟩ := entropy_at_frequency hk hkn (interior left_mem_uIcc)
  have xi := interior mem
  have e0 : 0 ≤ entropy r p := by
    have raw : 0 ≤ (n:ℝ)^2*entropy r p := e ▸ div_nonneg (sq_nonneg _) (by
      have := mul_pos xi.1 (sub_pos.mpr xi.2); positivity)
    exact nonneg_of_mul_nonneg_right raw (sq_pos_of_pos npos)
  have corr := (correction_bounds hk hkn).1
  have c0 : logCorrection n k ≤ 0 := by
    by_contra! h
    linarith only [mul_neg_of_neg_of_pos (neg_lt_zero.mpr npos) h,corr]
  have expBound : Real.exp (-(n:ℝ)*entropy r p+logCorrection n k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr npos.le) e0) c0)
  have rlo : (b.vmin:ℝ) ≤ r*(1-r) := varianceMin_sound (segment r right_mem_uIcc)
  have rootLo := (RationalRoot.real_bounds vpos.le).1.trans (Real.sqrt_le_sqrt rlo)
  have rootPos : (0:ℝ) < RationalRoot.lower b.vmin := by exact_mod_cast root
  have phi := gaussian_density_upper 0
  rw [gaussianPDFReal_zero_eq] at phi
  rw [normalized_mass hk hkn (interior left_mem_uIcc).1 (interior left_mem_uIcc).2]
  change _ ≤ (((39895/100000)/RationalRoot.lower b.vmin:ℚ):ℝ)
  push_cast
  calc
    _ ≤ (1/Real.sqrt (2*Real.pi))/Real.sqrt (r*(1-r))*1 :=
      mul_le_mul_of_nonneg_left expBound (by positivity)
    _ ≤ _ := by rw [mul_one]; exact div_le_div₀ (by norm_num) phi rootPos rootLo

end Sharp.UniformTail.MassCertificate
#print axioms Sharp.UniformTail.MassCertificate.upper_mass
