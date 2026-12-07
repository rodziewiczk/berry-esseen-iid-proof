module

public import UniformTail.Multi213.Strip213Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-16871/20000), (-4009/6250)⟩ (2167/20000) (19019/20000) (1027/2500) (67809/100000) (2167/20000) (3071/50000) (11361/8000),
      ⟨(257769979/10000000), (2090860597214816104219103309/2745081966060000000000000000), (167455000/856281321), (283814772424058130616893470539314651400588581901/13908855435045139412512126563000000000000000000), (199355527175002258036747435908309035263397198801927/5538151970389965839137712671317000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-4009/6250)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (13566841/10000000), (9387/6250), (322241/100000)⟩,
   ⟨(17969397647/35325482320), (31482787/20000000), (58319/2000000)⟩, (257769979/10000000), (150233/100000), (10058/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull2
#print axioms Sharp.UniformTail.Strip213Hull2.hull_noisy
