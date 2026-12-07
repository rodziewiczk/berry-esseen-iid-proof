module

public import UniformTail.Cell
public import UniformTail.UpperMass
public import UniformTail.UniformPrices
public import Sharp.ThirdMomentPrice

/-! When a cell has a measured lower bound on the third moment, it may
spend that excess once for a constant credit. The two variance prices then
pay for the Gaussian shift on their own. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail.Cell

def measuredCheck (b : Cell) : Bool :=
  let v := varianceFloor b.domain
  let G := normalPrice b.domain b.phase
  let s := b.witness
  let m := b.massCertificate
  decide (0 ≤ s.credit ∧ 0 < RationalRoot.lower m.vmin ∧
    s.credit*m.upperMass ≤ (40972/100000)*(b.domain.momentFloor-(1-2*v)/RationalRoot.lower v)) &&
    priceCheck s.lowerCluster ⟨0,0⟩ m.mass G 0 0 b.floor &&
    priceCheck s.upperCluster ⟨0,0⟩ m.mass G 0 0 b.floor

theorem measured_payment {b : Cell} (valid : b.measuredCheck) (pos : 0 < b.floor)
    {n k : ℕ} (hn : b.floor ≤ n) {P : ProbabilityMeasure ℝ} {H T : ℝ} (law : StandardizedLaw P)
    (box : b.domain.Realizes n P H) (off : b.offset.Contains ((k:ℝ)-(n:ℝ)*p P))
    (ok : b.massCertificate.check) (mpos : 0 < b.massCertificate.mass)
    (root : 0 < RationalRoot.lower (varianceFloor b.domain))
    (vpos : 0 < varianceFloor b.domain) (low : esseenConstant ≤ T)
    {tl tu : ℝ} (htl : tl ∈ Icc (0:ℝ) 1) (htu : tu ∈ Icc (0:ℝ) 1) :
    let M := Real.sqrt n*binomialMass n k (p P)
    let L := lowerAmountAt n P
    let U := upperAmountAt n P
    let s := b.witness
    let v := p P*(1-p P)
    let E := thirdAbsoluteMoment P-bernoulliMoment v
    (normalPrice b.domain b.phase:ℝ)*(L+U)+n*M*s.credit ≤ n*T*E +
      n*M*(L*s.lowerCluster.priceAt tl+U*s.upperCluster.priceAt tu) := by
  intro M L U s v E
  obtain ⟨parts,upper⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨data,lower⟩ := Bool.and_eq_true_iff.mp parts
  obtain ⟨credit,root',reserve⟩ := of_decide_eq_true data
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (pos.trans_le hn)
  have ⟨hl,hu,_,vlo,_,_,_⟩ := physical_variances pos hn law box
  have mlo := (b.massCertificate.sound ok hn box.mass off).2.2
  have mhi := b.massCertificate.upper_mass ok root' hn box.mass off
  have Mpos : 0 < M := ((Rat.cast_pos (K:=ℝ)).mpr mpos).trans_le mlo
  have rpos : (0:ℝ) < RationalRoot.lower (varianceFloor b.domain) := by exact_mod_cast root
  have tiny : v ≤ 1/2 := by dsimp [v];nlinarith only [sq_nonneg (p P-1/2)]
  have rr := (RationalRoot.real_bounds vpos.le).1.trans (Real.sqrt_le_sqrt vlo)
  have reference : bernoulliMoment v ≤ (1-2*(varianceFloor b.domain:ℝ))/RationalRoot.lower (varianceFloor b.domain) :=
    div_le_div₀ (by linarith only [vlo,tiny]) (by linarith only [vlo]) rpos rr
  have budget := (Rat.cast_le (K:=ℝ)).mpr reserve
  push_cast at budget
  have positive : (0:ℝ) ≤ s.credit := by exact_mod_cast credit
  have paid : M*s.credit ≤ (40972/100000)*E := by
    dsimp only [s,E]
    linarith only [budget,mul_le_mul_of_nonneg_right mhi positive,reference,box.rho]
  have Epos : 0 ≤ E := by linarith only [mul_nonneg Mpos.le positive,paid]
  have total := paid.trans (mul_le_mul_of_nonneg_right (esseen_enclosure.1.trans low) Epos)
  have neutral : (RationalRange.mk 0 0).Contains (0:ℝ) := by constructor <;> norm_num
  have left := price_sound hn lower neutral mlo htl
  have right := price_sound hn upper neutral mlo htu
  simp only [Rat.cast_zero,zero_mul,sub_zero] at left right
  linarith only [mul_le_mul_of_nonneg_left total npos.le,
    mul_le_mul_of_nonneg_left left hl,mul_le_mul_of_nonneg_left right hu]

end Sharp.UniformTail.Cell
#print axioms Sharp.UniformTail.Cell.measured_payment
