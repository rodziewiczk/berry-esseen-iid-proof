module

public import UniformTail.GroupCover

/-! A group uses indices into the phase file of its strip. The index type
keeps every polynomial reference in range. A leaf-free route carries the
threshold and phase intervals on which the sample count is impossible. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

inductive Address (size : ℕ) where
  | leaf (index : Fin size)
  | empty (floor : ℕ) (threshold phase : RationalRange)

def Address.destination {size : ℕ} (lookup : Fin size → Cell) : Address size → Group.Destination
  | .leaf i => .leaf (lookup i)
  | .empty n h z => .empty n h z

structure LayerSpec (size : ℕ) where
  threshold : RationalRange
  targets : List (Address size)

def LayerSpec.layer {size : ℕ} (lookup : Fin size → Cell) (l : LayerSpec size) : Group.Layer :=
  ⟨l.threshold,l.targets.map (Address.destination lookup)⟩

structure Family (size : ℕ) where
  group : Group
  slabs : List (LayerSpec size)

namespace Family

def check {size : ℕ} (f : Family size) (lookup : Fin size → Cell) : Bool :=
  f.group.covers (f.slabs.map (LayerSpec.layer lookup))

theorem excludes_noisy_maximizer {size : ℕ} {f : Family size} {lookup : Fin size → Cell}
    (valid : f.check lookup) (checked : ∀ i, (lookup i).Checked)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {n : ℕ} (hn : f.group.floor ≤ n)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (low : esseenConstant ≤ optimalConstant n)
    {H : ℝ} (parent : f.group.domain.Realizes n P H) (paid : f.group.budget.Holds n P)
    (noisy : 0 < lowerAmountAt n P+upperAmountAt n P) :
    Mixture.positiveCdfScore P n (H/Real.sqrt n) < optimalConstant n := by
  obtain ⟨l,hl,b,mem,k,u,floor,phys,phase,loc⟩ := Group.placement valid hn law parent paid noisy
  obtain ⟨slab,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨addr,_,hit⟩ := List.mem_map.mp mem
  cases addr with
  | leaf i =>
    have eq : lookup i = b := Group.Destination.leaf.inj hit
    exact Cell.excludes_noisy_maximizer (eq ▸ checked i) law floor previous low phys phase loc noisy
  | empty M h z => simp [Address.destination] at hit

end Family
end Sharp.UniformTail
#print axioms Sharp.UniformTail.Family.excludes_noisy_maximizer
