module

public import UniformTail.Multi211.Strip211Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip211Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip211Hull5.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(211/840), (53/210)⟩ ⟨(-16871/20000), (-879/25000)⟩ (13569/100000) (93907/100000) (20389/50000) (34877/50000) (13569/100000) (7533/100000) (139693/96000),
      ⟨(285281371/10000000), (2151974273891895506419103309/2736585464130000000000000000), (832100000/4249180971), (176320510599966558547055556638378332818467815672571681717083/8991444862790655279208543195912592089986937500000000000000), (579897773955991036695351472842934597533455965426587190567/16417747281369483389133922528289434135500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(211/840), (53/210)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (15014809/10000000), (148807/100000), (327361/100000)⟩,
   ⟨(1998180099/4322527741), (5539057661/3532548232), (364669/10000000)⟩, (285281371/10000000), (9307/6250), (326571/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip211Hull5
#print axioms Sharp.UniformTail.Strip211Hull5.hull_noisy
