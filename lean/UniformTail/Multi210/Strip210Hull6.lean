module

public import UniformTail.Multi210.Strip210Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip210Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip210Hull6.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/4), (211/840)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (13277/100000) (94037/100000) (4051/10000) (4313/6250) (13277/100000) (1823/25000) (11361/8000),
      ⟨(141680853/5000000), (2182861234247935207519103309/2732296424760000000000000000), (2073734375/10630090233), (502792577641926322697312844386185033877803087549/26008141336671376451475759006000000000000000000), (9313736191888222281989023167626850631178809469037527/264602611805602792672938715981218000000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/4), (211/840)⟩, ⟨(241729493761131127087/598674639737600000000), (441568529/1000000000)⟩, (7456887/5000000), (148337/100000), (163677/50000)⟩,
   ⟨(3902693041/8724690215), (156015201/100000000), (895487/25000000)⟩, (141680853/5000000), (148319/100000), (162887/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip210Hull6
#print axioms Sharp.UniformTail.Strip210Hull6.hull_noisy
