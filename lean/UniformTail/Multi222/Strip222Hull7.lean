module

public import UniformTail.Multi222.Strip222Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip222Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip222Hull7.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/140), (223/840)⟩ ⟨(-981/50000), (132857/100000)⟩ (2357/20000) (47303/50000) (10213/25000) (67701/100000) (2357/20000) (689/10000) (131172002430080650364210206551837080992908348635027827/95860103646989132802246827216479361063109600000000000),
      ⟨(6078993/250000), (166067552613223526756282119/252908596710000000000000000), (4299718750/21370287141), (39941709852912138667602844673533067109629/1975812694651742760255750000000000000000), (3298454395473623877380831407740441304693/95399096501204422900050000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (132857/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/140), (223/840)⟩, ⟨(711859244714668009/1952200000000000000), (2389220807/5000000000)⟩, (319947/250000), (75011/50000), (31599/10000)⟩,
   ⟨(11740441/25000000), (151711203/100000000), (1541299/50000000)⟩, (6078993/250000), (149993/100000), (62937/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip222Hull7
#print axioms Sharp.UniformTail.Strip222Hull7.hull_noisy
