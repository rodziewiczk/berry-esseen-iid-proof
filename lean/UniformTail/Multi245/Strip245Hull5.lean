module

public import UniformTail.Multi245.Strip245Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip245Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip245Hull5.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(7/24), (41/140)⟩ ⟨(-59/20000), (121561/100000)⟩ (5371/50000) (94733/100000) (18477/50000) (62679/100000) (5371/50000) (7179/100000) (6235393502019892713231466415698522062307994396257213/4858410539365820466856419418745703701209200000000000),
      ⟨(48732397/2500000), (136974002451282852113233701/318551408770000000000000000), (1014750000/4769793329), (714472150667189144178181039134695665769/31857298596912981423875000000000000000), (49865819687283647365398726564158965972591/1486009339569049282135750000000000000000)⟩⟩,
    slabs := [⟨⟨(-59/20000), (121561/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(7/24), (41/140)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (2564863/2500000), (35829/25000), (144923/50000)⟩,
   ⟨(25939827/50000000), (70940759/50000000), (2657279/100000000)⟩, (48732397/2500000), (17919/12500), (289203/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip245Hull5
#print axioms Sharp.UniformTail.Strip245Hull5.hull_noisy
