module

public import UniformTail.GroupRefinement

/-! Rounding the physical count coordinate gives a single phase u. Closed
threshold and phase intervals select a child containing those same two
coordinates. Endpoints also cover ties between two nearest integers. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail.Group

def roundCheck (g : Group) : Bool :=
  g.domain.check g.floor && decide (0 < g.floor ∧ 0 ≤ g.domain.probability.lo ∧
    0 ≤ g.floor*g.domain.probability.lo+g.domain.displacement.lo)

theorem place_count {g : Group} (valid : g.roundCheck) {n : ℕ} (hn : g.floor ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P) (parent : g.domain.Realizes n P H) :
    ∃ (k : ℕ) (u : ℝ), u ∈ Icc (-(1/2:ℝ)) (1/2) ∧ (k:ℝ)+u = n*p P+H/gap P := by
  obtain ⟨raw,prices⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨floor,p0,lowest⟩ := of_decide_eq_true prices
  obtain ⟨_,_,_,_,ordered,_,_⟩ := physical_variances floor hn law parent
  have residual := sub_nonneg.mpr ordered
  have budget := (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (g.floor:ℝ) ≤ n) residual).trans parent.total
  have disp := CountDomain.displacement_sound raw law parent.mass parent.threshold budget
  obtain ⟨j,u,_,_,range,loc⟩ := exists_count_phase (n := n) parent.mass disp
  have L := (Rat.cast_nonneg (K:=ℝ)).mpr lowest
  push_cast at L
  have lower := mul_le_mul (by exact_mod_cast hn : (g.floor:ℝ) ≤ n) parent.mass.1
    ((Rat.cast_nonneg (K:=ℝ)).mpr p0) (Nat.cast_nonneg n)
  have bound : (-1:ℝ) < (j:ℝ) := by linarith only [L,lower,loc,range.2,disp.1]
  have integer : (-1:ℤ) < j := by exact_mod_cast bound
  have j0 : 0 ≤ j := by omega
  have cast : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg j0
  exact ⟨j.toNat,u,range,by rwa [cast]⟩

/-- A terminal step either supplies a checked polynomial or excludes its
phase by an impossible range of sample sizes. -/
inductive Destination where
  | leaf (cell : Cell)
  | empty (floor : ℕ) (threshold phase : RationalRange)

def Destination.phase : Destination → RationalRange
  | .leaf b => b.phase
  | .empty _ _ z => z

def Destination.threshold : Destination → RationalRange
  | .leaf b => b.domain.threshold
  | .empty _ h _ => h

def emptyCheck (g : Group) (M : ℕ) (h z : RationalRange) : Bool :=
  let d := g.restricted h
  let prices := g.budget
  decide (0 < g.floor ∧ 0 ≤ g.domain.noise ∧ d.check g.floor ∧
    floorCheck g.floor M d z ∧ 0 < prices.lowerPrice ∧ 0 < prices.upperPrice ∧
    0 ≤ prices.scale ∧ 0 ≤ prices.base ∧ prices.allowance ≤ M*prices.base)

def Destination.check (g : Group) : Destination → Bool
  | .leaf b => g.childCheck b
  | .empty M h z => g.emptyCheck M h z

private theorem empty_excludes {g : Group} {M n k : ℕ} {h z : RationalRange} (ok : g.emptyCheck M h z)
    (hn : g.floor ≤ n) {P : ProbabilityMeasure ℝ} {H u : ℝ} (law : StandardizedLaw P)
    (parent : g.domain.Realizes n P H) (paid : g.budget.Holds n P)
    (noisy : 0 < lowerAmountAt n P+upperAmountAt n P) (hH : h.Contains H) (hu : z.Contains u)
    (coord : (k:ℝ)+u = n*p P+H/gap P) : False := by
  obtain ⟨floor,noise,raw,skips,lp,rp,scale,base,limit⟩ := of_decide_eq_true ok
  have restricted : (g.restricted h).Realizes n P H :=
    ⟨parent.mass,hH,parent.rho,parent.intercepts,parent.triangle,parent.total,parent.support⟩
  have enough := sample_floor skips raw hn noise law restricted hu coord
  obtain ⟨hl,hr,_,_,_,_,_⟩ := physical_variances floor hn law parent
  have lpos := (Rat.cast_pos (K:=ℝ)).mpr lp
  have rpos := (Rat.cast_pos (K:=ℝ)).mpr rp
  have spent := mul_pos (lt_min lpos rpos) noisy
  have l := mul_le_mul_of_nonneg_right (min_le_left (g.budget.lowerPrice:ℝ) (g.budget.upperPrice:ℝ)) hl
  have r := mul_le_mul_of_nonneg_right (min_le_right (g.budget.lowerPrice:ℝ) (g.budget.upperPrice:ℝ)) hr
  have lower : (g.budget.allowance:ℝ) ≤ (M:ℝ)*g.budget.base := by exact_mod_cast limit
  have end' := lower.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast enough : (M:ℝ) ≤ (n:ℝ)) ((Rat.cast_nonneg (K:=ℝ)).mpr base))
  have noBudget := mul_nonpos_of_nonneg_of_nonpos ((Rat.cast_nonneg (K:=ℝ)).mpr scale) (sub_nonpos.mpr end')
  unfold NoiseBudget.Holds at paid
  linarith only [spent,l,r,noBudget,paid]

structure Layer where
  threshold : RationalRange
  targets : List Destination

def Layer.check (l : Layer) (g : Group) : Bool :=
  coversRange Destination.phase (-1/2) (1/2) l.targets &&
    l.targets.all (fun dst => dst.check g && decide (dst.threshold.lo ≤ l.threshold.lo ∧
      l.threshold.hi ≤ dst.threshold.hi))

def covers (g : Group) (layers : List Layer) : Bool :=
  g.roundCheck && coversRange Layer.threshold g.domain.threshold.lo g.domain.threshold.hi layers &&
    layers.all (fun l => l.check g)

theorem placement {g : Group} {layers : List Layer} (cover : g.covers layers)
    {n : ℕ} (hn : g.floor ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (law : StandardizedLaw P) (parent : g.domain.Realizes n P H) (paid : g.budget.Holds n P)
    (noisy : 0 < lowerAmountAt n P+upperAmountAt n P) :
    ∃ l ∈ layers, ∃ b, Destination.leaf b ∈ l.targets ∧ ∃ (k : ℕ) (u : ℝ), b.floor ≤ n ∧
      b.domain.Realizes n P H ∧ b.phase.Contains u ∧ (k:ℝ)+u = n*p P+H/gap P := by
  obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp cover
  obtain ⟨rounding,thresholds⟩ := Bool.and_eq_true_iff.mp bounds
  obtain ⟨k,u,raw,coord⟩ := place_count rounding hn law parent
  obtain ⟨l,hl,hH⟩ := coversRange_sound _ thresholds parent.threshold
  obtain ⟨phases,children⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all l hl)
  have interval : u ∈ Icc (((-1/2:ℚ):ℝ)) (((1/2:ℚ):ℝ)) := by
    norm_num at raw ⊢
    exact raw
  obtain ⟨dst,mem,hu⟩ := coversRange_sound _ phases interval
  obtain ⟨child,ends⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp children dst mem)
  obtain ⟨lo,hi⟩ := of_decide_eq_true ends
  have wh : dst.threshold.Contains H :=
    ⟨((Rat.cast_le (K:=ℝ)).mpr lo).trans hH.1,hH.2.trans ((Rat.cast_le (K:=ℝ)).mpr hi)⟩
  cases dst with
  | leaf b =>
    have physical := realize_child child hn law parent paid wh hu coord
    exact ⟨l,hl,b,mem,k,u,physical.1,physical.2,hu,coord⟩
  | empty M h z => exact (empty_excludes child hn law parent paid noisy wh hu coord).elim

end Sharp.UniformTail.Group
#print axioms Sharp.UniformTail.Group.placement
