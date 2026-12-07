module

public import UniformTail.Multi267.Strip267Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip267Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip267Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(89/280), (67/210)⟩ ⟨(-150509/100000), (-7639/10000)⟩ (9237/100000) (95183/100000) (8581/25000) (3623/6250) (9237/100000) (6951/100000) (84924880763/70000000000),
      ⟨(152915287/10000000), (773554320573672244819103309/2936477481840000000000000000), (9581000000/43134858711), (830871727299847887796421343531706384099/33587500431523172618400000000000000000), (1122040556137177287171067844221785877787/34133151117467982468000000000000000000)⟩⟩,
    slabs := [⟨⟨(-150509/100000), (-7639/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(89/280), (67/210)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (8048173/10000000), (140271/100000), (134231/50000)⟩,
   ⟨(57281291/100000000), (33564103/25000000), (2188529/100000000)⟩, (152915287/10000000), (140271/100000), (133741/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip267Hull0
#print axioms Sharp.UniformTail.Strip267Hull0.hull_noisy
