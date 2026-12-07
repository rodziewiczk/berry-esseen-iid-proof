module

public import UniformTail.Multi210.Strip210Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip210Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip210Hull5.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/4), (211/840)⟩ ⟨(-16871/20000), (-4009/6250)⟩ (5639/50000) (94951/100000) (1003/2500) (68537/100000) (5639/50000) (193/3125) (82362533179356599136176649582530241287224729500129/57960418147845945242666373685189175995150000000000),
      ⟨(265542309/10000000), (2182861234247935207519103309/2732296424760000000000000000), (8294937500/42750988497), (165601194708131272121903924814826217129/8461465141981226382000000000000000000), (5001519323184729953726294742185994339547/139950310724089561357200000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-4009/6250)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/4), (211/840)⟩, ⟨(241729493761131127087/598674639737600000000), (441568529/1000000000)⟩, (13975911/10000000), (36973/25000), (326571/100000)⟩,
   ⟨(22682989/50000000), (7925827/5000000), (3058983/100000000)⟩, (265542309/10000000), (29567/20000), (325587/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip210Hull5
#print axioms Sharp.UniformTail.Strip210Hull5.hull_noisy
