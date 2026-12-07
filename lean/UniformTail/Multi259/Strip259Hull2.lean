module

public import UniformTail.Multi259.Strip259Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip259Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip259Hull2.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/120), (13/42)⟩ ⟨(-9793/12500), (44/3125)⟩ (13447/100000) (46613/50000) (4729/12500) (12391/20000) (13447/100000) (2387/25000) (565112549433549408044236754861553143983941016759/456653639622624253797372255656455491046250000000),
      ⟨(197907287/10000000), (928215838521989853619103309/2912473175850000000000000000), (9425000000/42686471079), (10437803430593324145930198362453374288999/462795025531689924060750000000000000000), (13290399397426908333397112659072471492201/418384852882215823558500000000000000000)⟩⟩,
    slabs := [⟨⟨(-9793/12500), (44/3125)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/120), (13/42)⟩, ⟨(1071859244714668009/3050312500000000000), (9675316699/20000000000)⟩, (10416173/10000000), (9131/6250), (279547/100000)⟩,
   ⟨(51258109/100000000), (517634/390625), (3205281/100000000)⟩, (197907287/10000000), (14613/10000), (278793/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip259Hull2
#print axioms Sharp.UniformTail.Strip259Hull2.hull_noisy
