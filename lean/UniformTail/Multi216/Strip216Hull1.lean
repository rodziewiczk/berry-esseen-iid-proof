module

public import UniformTail.Multi216.Strip216Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip216Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip216Hull1.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/35), (31/120)⟩ ⟨(-16871/20000), (-879/25000)⟩ (1099/12500) (11989/12500) (36771/100000) (7881/12500) (1099/12500) (127/2500) (545520728247010813539862402942785045067344346074190579591/389933886686398541358447080051816457069488074980000000000),
      ⟨(233544219/10000000), (25984944055671389622326017/35813307240000000000000000), (17243750/87877809), (65327765024317012732574498760838228087/3058739094226503246000000000000000000), (1622473897551164680974288055558460984171/43892959932723272574000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/35), (31/120)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9521936877/20000000000)⟩, (12291801/10000000), (140917/100000), (154879/50000)⟩,
   ⟨(414920679/795851272), (79094579/50000000), (235799/10000000)⟩, (233544219/10000000), (141059/100000), (154879/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip216Hull1
#print axioms Sharp.UniformTail.Strip216Hull1.hull_noisy
