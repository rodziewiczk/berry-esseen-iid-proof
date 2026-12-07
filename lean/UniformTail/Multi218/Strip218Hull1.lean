module

public import UniformTail.Multi218.Strip218Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip218Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip218Hull1.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(109/420), (73/280)⟩ ⟨(-83667/100000), (-107/5000)⟩ (4657/50000) (47837/50000) (37481/100000) (31891/50000) (4657/50000) (2713/50000) (4449664654834317120528157665863230656188790675561378867057/3202391791887498800907541924152006508490487407920000000000),
      ⟨(233544219/10000000), (71923252928133985137744567/102439006250000000000000000), (78703125/398206046), (17096105041418008745533999064644660776673/804461739739105922118750000000000000000), (244613082518353764913300561880204283083/6705304522098760284765625000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(109/420), (73/280)⟩, ⟨(28490902766075948728841/72710400000000000000000), (596849923/1250000000)⟩, (12291801/10000000), (142633/100000), (154879/50000)⟩,
   ⟨(908151571/1756097250), (78274009/50000000), (310019/12500000)⟩, (233544219/10000000), (71341/50000), (154879/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip218Hull1
#print axioms Sharp.UniformTail.Strip218Hull1.hull_noisy
