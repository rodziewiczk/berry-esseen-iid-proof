module

public import UniformTail.Multi261.Strip261Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip261Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip261Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(87/280), (131/420)⟩ ⟨(1949/100000), (718/625)⟩ (5061/50000) (11851/12500) (8781/25000) (14849/25000) (5061/50000) (7369/100000) (161702705569/131250000000),
      ⟨(168051599/10000000), (888229970964910451419103309/2918608401870000000000000000), (9464750000/43031920491), (140029103199595365817495266984945709260283/5845798275998099202556500000000000000000), (21171994454428154271006466890818211398573/643439917489393925076750000000000000000)⟩⟩,
    slabs := [⟨⟨(1949/100000), (718/625)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(87/280), (131/420)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (8844821/10000000), (141043/100000), (68487/25000)⟩,
   ⟨(55241127/100000000), (67819611/50000000), (2421949/100000000)⟩, (168051599/10000000), (70573/50000), (273367/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip261Hull2
#print axioms Sharp.UniformTail.Strip261Hull2.hull_noisy
