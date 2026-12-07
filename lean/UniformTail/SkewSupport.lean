module

public import UniformTail.PairedWeights

/-! Division by the certified gap turns the physical support bounds into
intervals for each conditional skew. These inequalities are independent of n. -/

@[expose] public section
open Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

def supportCheck (d : CountDomain) (s : Phase) : Bool :=
  let c := d.separation
  let l := s.lowerCluster
  let r := s.upperCluster
  decide (0 < c ∧ l.skewLo ≤ l.skewHi ∧ r.skewLo ≤ r.skewHi ∧
    l.skewLo*c ≤ -d.outwardLeft ∧ 1-c ≤ l.skewHi*c ∧
    r.skewLo*c ≤ c-1 ∧ d.outwardRight ≤ r.skewHi*c)

theorem support_sound {d : CountDomain} {s : Phase} (checked : supportCheck d s)
    {n : ℕ} {P : ProbabilityMeasure ℝ} {H : ℝ} (box : d.Realizes n P H) :
    let c : ℝ := d.separation
    (∀ᵐ x ∂lowerNoise P (gap P), x/c ∈ Icc (s.lowerCluster.skewLo:ℝ) s.lowerCluster.skewHi) ∧
    (∀ᵐ x ∂upperNoise P (gap P), x/c ∈ Icc (s.upperCluster.skewLo:ℝ) s.upperCluster.skewHi) := by
  intro c
  obtain ⟨sep,_,_,xl,xh,yl,yh⟩ := of_decide_eq_true checked
  have hc : 0 < c := (Rat.cast_pos (K:=ℝ)).mpr sep
  obtain ⟨a,b,ha,hb,width,left,right⟩ := box.support
  have L := (Rat.cast_le (K:=ℝ)).mpr xl
  have T := (Rat.cast_le (K:=ℝ)).mpr xh
  have U := (Rat.cast_le (K:=ℝ)).mpr yl
  have V := (Rat.cast_le (K:=ℝ)).mpr yh
  push_cast at L T U V
  constructor
  · filter_upwards [left] with x hx
    exact ⟨(le_div_iff₀ hc).mpr (L.trans (abs_le.mp hx.2).1),
      (div_le_iff₀ hc).mpr (hx.1.trans ((by linarith only [hb,width] : a ≤ 1-(d.separation:ℝ)).trans T))⟩
  · filter_upwards [right] with x hx
    exact ⟨(le_div_iff₀ hc).mpr (U.trans ((by linarith only [ha,width] : (d.separation:ℝ)-1 ≤ -b).trans hx.1)),
      (div_le_iff₀ hc).mpr ((abs_le.mp hx.2).2.trans V)⟩

end Sharp.UniformTail
