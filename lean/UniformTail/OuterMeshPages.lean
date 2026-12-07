module
public import UniformTail.OuterMeshRows

/-! Computing sixteen consecutive endpoint tests at a time bounds peak
kernel memory. Euclidean division assigns every endpoint of the full
closed strip to its page, including its right endpoint. -/

@[expose] public section
open BerryEsseen.BinaryGrid
namespace Sharp.UniformTail.OuterRows

def page (n a len b : ℕ) : Bool :=
  (List.range 16).all fun j =>
    decide (len < 16*b+j) || outerEndpoint n (a+16*b+j)

theorem strip_of_pages {n a len : ℕ}
    (checked : ∀ b : Fin (len/16+1), page n a len b.val) : outerStrip n a len := by
  apply List.all_eq_true.mpr
  intro x mem
  have within : x ≤ len := by have := List.mem_range.mp mem; omega
  let b : Fin (len/16+1) := ⟨x/16,by omega⟩
  let j := x%16
  have equal : 16*b.val+j = x := by dsimp [b,j]; omega
  have hit := List.all_eq_true.mp (checked b) j (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change (decide (len < 16*b.val+j) || outerEndpoint n (a+16*b.val+j)) = true at hit
  rw [Nat.add_assoc,equal] at hit
  simpa only [decide_eq_false (not_lt_of_ge within),Bool.false_or] using hit

end Sharp.UniformTail.OuterRows
#print axioms Sharp.UniformTail.OuterRows.strip_of_pages
