module

public import UniformTail.Multi254.Strip254Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip254Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip254Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(127/420), (17/56)⟩ ⟨(-189/100000), (58869/50000)⟩ (5201/50000) (94767/100000) (35839/100000) (12163/20000) (5201/50000) (73/1000) (27558768393534284815586970949176691889058133909439/21974664944953221533693751341111533267710312500000),
      ⟨(89676523/5000000), (38223404850081050337744567/107286609920000000000000000), (26562500/122469669), (1875171844376426635110233646884551537487/80539047402402633318400000000000000000), (2334809925911288020295217143318543655441/70374836111512834048000000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (58869/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(127/420), (17/56)⟩, ⟨(69820598821888108729/195220000000000000000), (9689869391/20000000000)⟩, (4719817/5000000), (141863/100000), (28073/10000)⟩,
   ⟨(13438227/25000000), (138292081/100000000), (2524141/100000000)⟩, (89676523/5000000), (141881/100000), (140061/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip254Hull2
#print axioms Sharp.UniformTail.Strip254Hull2.hull_noisy
