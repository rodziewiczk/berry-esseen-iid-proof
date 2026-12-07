module

public import UniformTail.Multi224.Strip224Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip224Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip224Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(4/15), (15/56)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6443/50000) (5871/6250) (9403/25000) (66611/100000) (6443/50000) (7781/100000) (94955413941779061697619818849034952020142665133944845304971/69857059779081438929616723437047114654691499219195200000000),
      ⟨(126082043/5000000), (196719021295375488013233701/309989919260000000000000000), (320312500/1578738791), (43660662361925899331010452148154446659182187011997/2107142687034957309972371262433000000000000000000), (11767008911838165014280736505483625018611728247483/342893005591131860005141270319000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(4/15), (15/56)⟩, ⟨(279587535546975152596029/665945103484160000000000), (179445299/400000000)⟩, (6635897/5000000), (28543/20000), (311881/100000)⟩,
   ⟨(4256773881/8888272286), (14906097/10000000), (3342523/100000000)⟩, (126082043/5000000), (142703/100000), (310421/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip224Hull3
#print axioms Sharp.UniformTail.Strip224Hull3.hull_noisy
