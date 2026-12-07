module

public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

/-! Join adjacent probability strips without inspecting their certificates.
The two premises share one integer cut. An individual strip may contain
many threshold windows, all of which its local proof has already covered. -/

@[expose] public section
open Sharp.FixedIndex
namespace Sharp.UniformTail

def NoisyStripCover (lo hi : ℕ) : Prop :=
  ∀ i : Fin 840, lo ≤ i.val → i.val ≤ hi →
    ∀ a ∈ stripRows Windows.allWindows i, NoisyRowExcluded i a

theorem NoisyStripCover.adjacent {lo cut hi : ℕ}
    (left : NoisyStripCover lo cut) (right : NoisyStripCover (cut+1) hi) :
    NoisyStripCover lo hi := by
  intro i low high a member
  by_cases before : i.val ≤ cut
  · exact left i low before a member
  · exact right i (by omega) high a member

theorem NoisyStripCover.single {j : Fin 840}
    (strip : ∀ a ∈ stripRows Windows.allWindows j, NoisyRowExcluded j a) :
    NoisyStripCover j.val j.val := by
  intro i lo hi
  have eq : i = j := Fin.ext (le_antisymm hi lo)
  subst i
  exact strip

end Sharp.UniformTail
