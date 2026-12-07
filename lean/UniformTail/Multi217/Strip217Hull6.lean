module

public import UniformTail.Multi217.Strip217Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip217Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip217Hull6.txt"
private theorem count : cells.length = 13 := by decide +kernel
private def lookup (i : Fin 13) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 13) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 13 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/120), (109/420)⟩ ⟨(-2141/100000), (33843/25000)⟩ (2991/25000) (23651/25000) (41903/100000) (34401/50000) (2991/25000) (6779/100000) (2534103478014888532952626377805074240050907739764559/1824402070153362209725617937061874168849900000000000),
      ⟨(254755401/10000000), (1971274220000657299819103309/2761752161700000000000000000), (8474750000/42700888251), (6081340342059944670423065728522808025953/307692485203100275416600000000000000000), (543269907793810289429991395161622770913951/15573694793723512463493000000000000000000)⟩⟩,
    slabs := [⟨⟨(-2141/100000), (133231/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(133231/200000), (33843/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/120), (109/420)⟩, ⟨(711859244714668009/1952200000000000000), (596849923/1250000000)⟩, (13408179/10000000), (151961/100000), (321417/100000)⟩,
   ⟨(22972221/50000000), (154083433/100000000), (3172589/100000000)⟩, (254755401/10000000), (76023/50000), (6413/2000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip217Hull6
#print axioms Sharp.UniformTail.Strip217Hull6.hull_noisy
