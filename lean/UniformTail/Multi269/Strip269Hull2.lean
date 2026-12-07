module

public import UniformTail.Multi269.Strip269Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip269Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip269Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(269/840), (9/28)⟩ ⟨(2709/100000), (55891/50000)⟩ (979/10000) (94871/100000) (4297/12500) (57821/100000) (979/10000) (3713/50000) (338005847899/280000000000),
      ⟨(77977007/5000000), (7445351055925180228475791/29719765530000000000000000), (89062500/398910127), (2116631522921789931336125376036166397987/85650856517782438018500000000000000000), (33171960240362864613107435292020381487/1018229520762439735750000000000000000)⟩⟩,
    slabs := [⟨⟨(2709/100000), (55891/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(269/840), (9/28)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (4104053/5000000), (3513/2500), (5339/2000)⟩,
   ⟨(56976593/100000000), (132746547/100000000), (576931/25000000)⟩, (77977007/5000000), (70263/50000), (13299/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip269Hull2
#print axioms Sharp.UniformTail.Strip269Hull2.hull_noisy
