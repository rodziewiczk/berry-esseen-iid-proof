module

public import UniformTail.Multi219.Strip219Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip219Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip219Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(73/280), (11/42)⟩ ⟨(-20649/12500), (-41833/50000)⟩ (9437/100000) (47841/50000) (19651/50000) (33501/50000) (9437/100000) (1371/25000) (334788273234096301303091714080486581039084243231179/241846886413176831820516884123803805330307500000000),
      ⟨(57390659/2500000), (1912801519463577897619103309/2769927797070000000000000000), (68750000/346736691), (35254663034339946196325243987536741477/1705903488716642581500000000000000000), (74165350054847390700540618215731044107/2085489697927801093031250000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-41833/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(73/280), (11/42)⟩, ⟨(711859244714668009/1952200000000000000), (596849923/1250000000)⟩, (3020561/2500000), (146807/100000), (39693/12500)⟩,
   ⟨(48926533/100000000), (156048633/100000000), (626219/25000000)⟩, (57390659/2500000), (36703/25000), (79057/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip219Hull0
#print axioms Sharp.UniformTail.Strip219Hull0.hull_noisy
