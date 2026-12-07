module

public import UniformTail.Multi210.Strip210Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip210Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip210Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/4), (211/840)⟩ ⟨(-16871/20000), (-879/25000)⟩ (12643/100000) (1179/1250) (43079/100000) (68959/100000) (12643/100000) (7063/100000) (52213970892248837919208502019703681352965082841598976956949/36749854440368481154143299340370354188715196341837500000000),
      ⟨(140828779/5000000), (2182861234247935207519103309/2732296424760000000000000000), (8294937500/42593276313), (979996118409826164110487982409876111699071902449/48987177708563479128841008534000000000000000000), (37734548851667477405494405157228227956036533251243/1053694820526809404327503126714000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/4), (211/840)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (7412041/5000000), (154187/100000), (16307/5000)⟩,
   ⟨(17969397647/35325482320), (156790933/100000000), (3416607/100000000)⟩, (140828779/5000000), (38567/25000), (40743/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip210Hull1
#print axioms Sharp.UniformTail.Strip210Hull1.hull_noisy
