module

public import UniformTail.Multi263.Strip263Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip263Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip263Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(263/840), (11/35)⟩ ⟨(-30469/20000), (-38651/50000)⟩ (4681/50000) (95169/100000) (34653/100000) (29403/50000) (4681/50000) (3451/50000) (428973846041/350000000000),
      ⟨(19830509/1250000), (94347158754203449913233701/324961536200000000000000000), (352000000/1596827141), (16044044644676364257650985260076579833289/658414786484626196578000000000000000000), (14866399409402253046426956952554294745437/449761307521866877306000000000000000000)⟩⟩,
    slabs := [⟨⟨(-30469/20000), (-38651/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(263/840), (11/35)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (1043711/1250000), (8781/6250), (8496/3125)⟩,
   ⟨(28227641/50000000), (8484399/6250000), (2235073/100000000)⟩, (19830509/1250000), (140491/100000), (271299/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip263Hull0
#print axioms Sharp.UniformTail.Strip263Hull0.hull_noisy
