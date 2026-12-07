module

public import UniformTail.Multi222.Strip222Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip222Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip222Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/140), (223/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (12619/100000) (5881/6250) (3757/10000) (66187/100000) (12619/100000) (7499/100000) (132971/96000),
      ⟨(25382081/1000000), (166067552613223526756282119/252908596710000000000000000), (4299718750/21323722833), (33887658381172233140769670077927971232600041859843049984981/1643213362226974679401039626874120029436500000000000000000), (1899529663024230642569258083923001172636976738032474394551/54731380778276500779532469475137488095187500000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/140), (223/840)⟩, ⟨(279587535546975152596029/676561358652160000000000), (8968611613/20000000000)⟩, (1335899/1000000), (142503/100000), (311881/100000)⟩,
   ⟨(4225207419/8888272286), (108174848605/71748892904), (1646887/50000000)⟩, (25382081/1000000), (142521/100000), (310969/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip222Hull3
#print axioms Sharp.UniformTail.Strip222Hull3.hull_noisy
