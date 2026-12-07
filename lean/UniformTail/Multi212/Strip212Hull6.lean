module

public import UniformTail.Multi212.Strip212Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull6.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-16871/20000), (-4009/6250)⟩ (5567/50000) (9497/10000) (1567/4000) (4259/6250) (5567/50000) (1549/25000) (11361/8000),
      ⟨(260171921/10000000), (235700821653428422813233701/304538585470000000000000000), (231859375/1188214867), (13128400797718173103674086186356628423169/662162122265225205963500000000000000000), (1494796814342955082352883288695123145651/41956233238595572962100000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-4009/6250)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (13693259/10000000), (145857/100000), (324209/100000)⟩,
   ⟨(45818663/100000000), (1969643/1250000), (750717/25000000)⟩, (260171921/10000000), (18227/12500), (323237/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull6
#print axioms Sharp.UniformTail.Strip212Hull6.hull_noisy
