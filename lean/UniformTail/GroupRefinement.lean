module

public import UniformTail.CellCheck
public import UniformTail.GroupBudget
public import UniformTail.SampleFloor

/-! When a phase excludes early integer counts, its floor can increase and
its allowed noise can decrease. Both changes are justified for the same
law P and threshold H already located in the parent enclosure. -/

@[expose] public section
noncomputable section
open Real MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

structure Group where
  floor : ℕ
  domain : CountDomain
  budget : NoiseBudget

namespace Group

def restricted (g : Group) (h : RationalRange) : CountDomain :=
  let d := g.domain
  Cell.domainFromBounds g.floor d.probability h d.noise d.separation d.outwardLeft
    d.outwardRight d.lowerNoise d.upperNoise d.momentFloor

def childCheck (g : Group) (b : Cell) : Bool :=
  let original := g.restricted b.domain.threshold
  let d := b.domain
  decide (0 < g.floor ∧ 0 ≤ g.domain.noise ∧ g.floor ≤ b.floor ∧
    d.probability = g.domain.probability ∧ d.separation = g.domain.separation ∧
    d.outwardLeft = g.domain.outwardLeft ∧ d.outwardRight = g.domain.outwardRight ∧
    d.momentFloor ≤ g.domain.momentFloor ∧ max d.lowerNoise d.upperNoise ≤ d.noise ∧
    original.check g.floor ∧ floorCheck g.floor b.floor original b.phase ∧
    g.budget.check b.floor d.lowerNoise d.upperNoise)

theorem noise_total {L U a b V : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ U) (ha : 0 < a) (hb : 0 < b)
    (va : a ≤ V) (vb : b ≤ V) (triangle : L/a+U/b ≤ 1) : L+U ≤ V := by
  have l := mul_le_mul_of_nonneg_left va (div_nonneg hl ha.le)
  have r := mul_le_mul_of_nonneg_left vb (div_nonneg hu hb.le)
  rw [div_mul_cancel₀ _ ha.ne'] at l
  rw [div_mul_cancel₀ _ hb.ne'] at r
  have sum := mul_le_mul_of_nonneg_right triangle (ha.le.trans va)
  linarith only [l,r,sum]

theorem realize_child {g : Group} {b : Cell} (valid : g.childCheck b)
    {n k : ℕ} (hn : g.floor ≤ n) {P : ProbabilityMeasure ℝ} {H u : ℝ}
    (law : StandardizedLaw P) (parent : g.domain.Realizes n P H) (paid : g.budget.Holds n P)
    (hH : b.domain.threshold.Contains H) (hu : b.phase.Contains u)
    (coord : (k:ℝ)+u = n*p P+H/gap P) : b.floor ≤ n ∧ b.domain.Realizes n P H := by
  obtain ⟨pos,noise,_,pEq,gapEq,lEq,rEq,rho,cap,raw,skipped,prices⟩ := of_decide_eq_true valid
  have restricted : (g.restricted b.domain.threshold).Realizes n P H :=
    ⟨parent.mass,hH,parent.rho,parent.intercepts,parent.triangle,parent.total,parent.support⟩
  have floor := sample_floor skipped raw hn noise law restricted hu coord
  obtain ⟨hl,hr,_,_,_,_,scale⟩ := physical_variances pos hn law parent
  have triangle := NoiseBudget.triangle floor paid prices hl hr
  obtain ⟨_,_,_,lpos,rpos,_,_⟩ := of_decide_eq_true prices
  have left : b.domain.lowerNoise ≤ b.domain.noise := (le_max_left _ _).trans cap
  have right : b.domain.upperNoise ≤ b.domain.noise := (le_max_right _ _).trans cap
  have total := noise_total hl hr ((Rat.cast_pos (K:=ℝ)).mpr lpos) ((Rat.cast_pos (K:=ℝ)).mpr rpos)
    ((Rat.cast_le (K:=ℝ)).mpr left) ((Rat.cast_le (K:=ℝ)).mpr right) triangle
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (pos.trans_le hn)
  refine ⟨floor,?_,hH,((Rat.cast_le (K:=ℝ)).mpr rho).trans parent.rho,⟨lpos,rpos⟩,triangle,?_,?_⟩
  · rw [pEq];exact parent.mass
  · rw [scale,mul_div_cancel₀ _ npos.ne']
    exact total
  · obtain ⟨a,c,ha,hc,width,neg,pos'⟩ := parent.support
    exact ⟨a,c,ha,hc,gapEq ▸ width,lEq ▸ neg,rEq ▸ pos'⟩

end Group
end Sharp.UniformTail
#print axioms Sharp.UniformTail.Group.realize_child
