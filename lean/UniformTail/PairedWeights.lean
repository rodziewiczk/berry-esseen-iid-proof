module

public import UniformTail.NoiseWeights
public import UniformTail.Displacement

/-! Conditional on k positive observations, the two count deviations have
opposite signs. The bounds below use the same p, k and n for both signs. -/

@[expose] public section
noncomputable section
open Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

def reflectedOffset (z : RationalRange) : RationalRange := ⟨-z.hi,-z.lo⟩

def weightsCheck (N : ℕ) (d : CountDomain) (phase : RationalRange) (s : Phase) : Bool :=
  let z := displacement d phase
  decide (0 < N ∧ 0 < d.probability.lo ∧ 0 < d.probability.complement.lo ∧
    s.lowerCluster.amount = d.lowerNoise ∧ s.upperCluster.amount = d.upperNoise) &&
    checkWeight s.lowerCluster d.separation (countFactor N d.probability.complement (reflectedOffset z)) &&
    checkWeight s.upperCluster d.separation (countFactor N d.probability z)

/-- The two variance multipliers use the physical noise amounts appearing
in the triangle of the parent box. This also covers zero conditional variance. -/
theorem weights_sound {N n k : ℕ} {d : CountDomain} {z : RationalRange} {s : Phase}
    (checked : weightsCheck N d z s) (hn : N ≤ n) (hk : k ≤ n)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (prob : d.probability.Contains (p P))
    (delta : (displacement d z).Contains ((k:ℝ)-(n:ℝ)*p P)) :
    let l := s.lowerCluster
    let h := s.upperCluster
    let c : ℝ := d.separation
    ((n-k:ℕ):ℝ)*conditionalMoment (lowerNoise P (gap P)) c 2 ∈
      Icc ((lowerAmountAt n P/d.lowerNoise)*l.varianceLo) ((lowerAmountAt n P/d.lowerNoise)*l.varianceHi) ∧
    (k:ℝ)*conditionalMoment (upperNoise P (gap P)) c 2 ∈
      Icc ((upperAmountAt n P/d.upperNoise)*h.varianceLo) ((upperAmountAt n P/d.upperNoise)*h.varianceHi) := by
  intro l h c
  obtain ⟨firstChecks,upper⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨guard,lower⟩ := Bool.and_eq_true_iff.mp firstChecks
  obtain ⟨Npos,ppos,qpos,el,eu⟩ := of_decide_eq_true guard
  have hp := law.real_positive_weight_mem_Ioo
  change p P ∈ Ioo (0:ℝ) 1 at hp
  have opposite : (reflectedOffset (displacement d z)).Contains (((n-k:ℕ):ℝ)-(n:ℝ)*(1-p P)) := by
    change ((-_:ℚ):ℝ) ≤ _ ∧ _ ≤ ((-_:ℚ):ℝ)
    rw [Nat.cast_sub hk]
    push_cast
    constructor <;> linarith only [delta.1,delta.2]
  have lf := countFactor_sound Npos hn qpos (RationalRange.complement_mem prob) opposite
  have uf := countFactor_sound Npos hn ppos prob delta
  have left := weight_sound lower (sub_pos.mpr hp.2) (Npos.trans_le hn) lf (lowerNoise P (gap P))
  have right := weight_sound upper hp.1 (Npos.trans_le hn) uf (upperNoise P (gap P))
  rw [el] at left
  rw [eu] at right
  exact ⟨left,right⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.weights_sound
