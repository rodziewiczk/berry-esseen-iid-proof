module

public import UniformTail.Multi268.Strip268Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip268Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip268Hull1.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(67/210), (269/840)⟩ ⟨(-76391/100000), (271/10000)⟩ (6631/50000) (46583/50000) (37133/100000) (60401/100000) (6631/50000) (9857/100000) (242034917953/200000000000),
      ⟨(93067453/5000000), (755211996882632543719103309/2939378123430000000000000000), (4799968750/21364989849), (1114061262697618445529555411682147931491/47887528624981457492062500000000000000), (11824442397762810059187835014679464309509/377796550619266058059500000000000000000)⟩⟩,
    slabs := [⟨⟨(-76391/100000), (271/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(67/210), (269/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (4898287/5000000), (72789/50000), (271847/100000)⟩,
   ⟨(26473517/50000000), (128982441/100000000), (1553311/50000000)⟩, (93067453/5000000), (145651/100000), (67711/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip268Hull1
#print axioms Sharp.UniformTail.Strip268Hull1.hull_noisy
