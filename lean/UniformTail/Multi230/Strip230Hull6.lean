module

public import UniformTail.Multi230.Strip230Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip230Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip230Hull6.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(23/84), (11/40)⟩ ⟨(-981/50000), (64489/50000)⟩ (1441/12500) (94597/100000) (9871/25000) (65979/100000) (1441/12500) (3533/50000) (75756330364259949666800947025989671204741369822553/56663103900225293748312528262704321907200000000000),
      ⟨(56505449/2500000), (25506944169478431516176243/44651427750000000000000000), (4984375/24261711), (1475601664068367024695638756841258383/70473573886139661703125000000000000), (27336463522206812942041444203795330541/800210665239174692250000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (64489/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(23/84), (11/40)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (2973971/2500000), (147427/100000), (153291/50000)⟩,
   ⟨(3034763/6250000), (74009357/50000000), (738289/25000000)⟩, (56505449/2500000), (147521/100000), (305519/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip230Hull6
#print axioms Sharp.UniformTail.Strip230Hull6.hull_noisy
