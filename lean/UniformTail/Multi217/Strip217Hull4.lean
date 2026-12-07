module

public import UniformTail.Multi217.Strip217Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip217Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip217Hull4.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/120), (109/420)⟩ ⟨(-83667/100000), (-107/5000)⟩ (3477/25000) (46833/50000) (10107/25000) (69449/100000) (3477/25000) (2/25) (11361/8000),
      ⟨(34319149/1250000), (1971274220000657299819103309/2761752161700000000000000000), (8474750000/42481925577), (67512367926597266141619824574031865096394720529845573889543/3387530041644028037251438313237817831519000000000000000000), (749105436994726334354875245649687959978598935233365185691759/21621437736068855312419223357771849080623000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/120), (109/420)⟩, ⟨(23193972914551346987043/57221600000000000000000), (4449664531/10000000000)⟩, (1806271/1250000), (14821/10000), (322627/100000)⟩,
   ⟨(4024246593/8645055482), (109079624609/71194632496), (3669103/100000000)⟩, (34319149/1250000), (148353/100000), (321277/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip217Hull4
#print axioms Sharp.UniformTail.Strip217Hull4.hull_noisy
