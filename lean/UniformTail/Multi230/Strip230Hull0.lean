module

public import UniformTail.Multi230.Strip230Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip230Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip230Hull0.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(23/84), (11/40)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (1253/12500) (1191/1250) (7671/20000) (65381/100000) (1253/12500) (6193/100000) (528164080154677004200512576281051920577871072201179/394549102470261000976957173122776162190400000000000),
      ⟨(106680497/5000000), (25506944169478431516176243/44651427750000000000000000), (1993750/9742229), (82197742411273072806894415100895364543/3840480612911602372875000000000000000), (82566514373961477076382155715122568971/2383521291571382506500000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(23/84), (11/40)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (5614763/5000000), (18151/12500), (152923/50000)⟩,
   ⟨(25080263/50000000), (74907621/50000000), (257771/10000000)⟩, (106680497/5000000), (14531/10000), (304787/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip230Hull0
#print axioms Sharp.UniformTail.Strip230Hull0.hull_noisy
