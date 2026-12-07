module

public import UniformTail.Multi258.Strip258Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip258Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip258Hull2.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/140), (37/120)⟩ ⟨(-9793/12500), (44/3125)⟩ (13539/100000) (233/250) (18987/50000) (311/500) (13539/100000) (4783/50000) (345713865450445478839449594435672713628295406554331/278706841764056867465474363134162070927840000000000),
      ⟨(199829099/10000000), (135505556331147079245586187/415624530150000000000000000), (47984375/217725579), (7741858573037011866870650474606908103/344907011904268719300000000000000000), (86303524513985633854263467759820347827/2716747149412566557625000000000000000)⟩⟩,
    slabs := [⟨⟨(-9793/12500), (44/3125)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/140), (37/120)⟩, ⟨(1071859244714668009/3050312500000000000), (9675316699/20000000000)⟩, (10517321/10000000), (73171/50000), (280891/100000)⟩,
   ⟨(50996741/100000000), (8302171/6250000), (808269/25000000)⟩, (199829099/10000000), (73157/50000), (139913/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip258Hull2
#print axioms Sharp.UniformTail.Strip258Hull2.hull_noisy
