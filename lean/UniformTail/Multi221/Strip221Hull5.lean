module

public import UniformTail.Multi221.Strip221Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip221Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip221Hull5.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(221/840), (37/140)⟩ ⟨(-83667/100000), (-107/5000)⟩ (6943/50000) (93599/100000) (40267/100000) (13747/20000) (6943/50000) (4089/50000) (11361/8000),
      ⟨(33176793/1250000), (206134349367388721713233701/308666486730000000000000000), (59546875/295156253), (645253846931206335297981365624887001368309/32058881451831118523026500000000000000000), (50266605844841320430283427699004852118523/1470763001418814175752750000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(221/840), (37/140)⟩, ⟨(284955195659619428909301/697648583605760000000000), (8968611613/20000000000)⟩, (1746147/1250000), (37037/25000), (159167/50000)⟩,
   ⟨(86993010449/185199892038), (105839077477/70552339824), (226403/6250000)⟩, (33176793/1250000), (148223/100000), (39603/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip221Hull5
#print axioms Sharp.UniformTail.Strip221Hull5.hull_noisy
