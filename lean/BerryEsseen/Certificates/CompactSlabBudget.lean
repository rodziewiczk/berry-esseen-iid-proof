module

public import BerryEsseen.Analysis.CompactPrawitzSlab
public import BerryEsseen.Certificates.FourierIntervalBounds

/-! # Combining compact slab budgets

The quadrature sums and tail are rounded up. The available budget is rounded
down, after deducting the singular endpoint allowance. Contiguous parameter
intervals can be joined using their common integer endpoint. -/

@[expose] public section
namespace BerryEsseen

/-- The real scalar estimate on a closed interval of parameter ticks. -/
def CompactCapOn (lo hi : Nat) : Prop :=
  ∀ a ∈ Set.Icc ((lo:ℝ)/60000) ((hi:ℝ)/60000), uniformPrawitzCap a ≤ 4097/10000

theorem CompactCapOn.join {lo mid hi : Nat} (h₁ : CompactCapOn lo mid)
    (h₂ : CompactCapOn mid hi) : CompactCapOn lo hi := by
  intro a ha
  rcases le_total a ((mid:ℝ)/60000) with h | h
  · exact h₁ a ⟨ha.1,h⟩
  · exact h₂ a ⟨h,ha.2⟩

theorem compactCap_full_of_ticks (h : CompactCapOn 600 80000) :
    ∀ a ∈ Set.Icc (1/100 : ℝ) (4/3), uniformPrawitzCap a ≤ 4097/10000 := by
  intro a ha
  apply h
  norm_num at ha ⊢
  exact ha

/-- The fraction 126099/320000 is the target minus the endpoint reserve. -/
def compactSlabBudget (lo : Nat) (low high tail : SInt) : Bool :=
  SInt.ble ((low.add high).add tail)
    (DInterval.ofURat ⟨Nat.mul lo 126099,19200000000⟩).lo

theorem compactSlabBudget_sound {lo : Nat} {low high tail : SInt}
    (h : compactSlabBudget lo low high tail = true) :
    (1001/64000)*((lo:ℝ)/60000) + low.toReal + high.toReal + tail.toReal ≤
      (4097/10000)*((lo:ℝ)/60000) := by
  have hg := (SInt.ble_iff_toReal_le _ _).mp h
  have hq := (DInterval.mem_ofURat (q := ⟨Nat.mul lo 126099,19200000000⟩) (Nat.ble_eq_true_of_le (by decide : 1 ≤ 19200000000))).1
  rw [SInt.toReal_add, SInt.toReal_add] at hg
  have hh := hg.trans hq
  simp [URat.toReal, Nat.cast_mul] at hh
  linarith

end BerryEsseen
