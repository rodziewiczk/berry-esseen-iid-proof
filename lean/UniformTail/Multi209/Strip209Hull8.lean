module

public import UniformTail.Multi209.Strip209Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip209Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip209Hull8.txt"
private theorem count : cells.length = 19 := by decide +kernel
private def lookup (i : Fin 19) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 19) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 19 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(209/840), (1/4)⟩ ⟨(-3517/100000), (139283/100000)⟩ (1521/12500) (94629/100000) (4313/10000) (14003/20000) (1521/12500) (41/625) (37856458690372584188103328442182373576915663504747/26586279018459318666487929622229871925742500000000),
      ⟨(274079237/10000000), (11714117862163888405392081/14433756730000000000000000), (9375000/48348721), (10634511607383727466595171848891948770297/556643174348818382924500000000000000000), (204338079427356488515790158857065858523/5766286919982453354500000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (67883/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨18, by decide⟩]⟩,
      ⟨⟨(67883/100000), (139283/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨18, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(209/840), (1/4)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (14425223/10000000), (77191/50000), (330121/100000)⟩,
   ⟨(44377181/100000000), (19763091/12500000), (1651279/50000000)⟩, (274079237/10000000), (154447/100000), (8233/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip209Hull8
#print axioms Sharp.UniformTail.Strip209Hull8.hull_noisy
