module

public import UniformTail.Multi241.Strip241Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip241Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip241Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(241/840), (121/420)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (3113/25000) (9397/10000) (7717/20000) (3991/6250) (3113/25000) (1629/20000) (84513739384562397254139120904643303680220803417068730196053549/65182163747093401797865681451542553590444624226815950000000000),
      ⟨(43448877/2000000), (120700298966882224856282119/259374247020000000000000000), (9044750000/42734557719), (144849252771318670661923736558983452423210276059591/6614483648919037934513620406103000000000000000000), (49392178669565663896971281096580341552747010137759/1475404940641704572499880506549000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(241/840), (121/420)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9521936877/20000000000)⟩, (2286783/2000000), (914/625), (36693/12500)⟩,
   ⟨(4736746219/9144766935), (28324413/20000000), (3096241/100000000)⟩, (43448877/2000000), (146233/100000), (36693/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip241Hull3
#print axioms Sharp.UniformTail.Strip241Hull3.hull_noisy
