module

public import UniformTail.Multi262.Strip262Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip262Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip262Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(131/420), (263/840)⟩ ⟨(-76549/50000), (-38651/50000)⟩ (4741/50000) (95123/100000) (6971/20000) (29531/50000) (4741/50000) (6959/100000) (688136941839/560000000000),
      ⟨(80452897/5000000), (78960650836715522756282119/265603845780000000000000000), (9484437500/43099951797), (76654173348414035885456079577936179243881/3162881971725669727989000000000000000000), (487946172992811371465579322053801659874279/14776096917803632505367000000000000000000)⟩⟩,
    slabs := [⟨⟨(-76549/50000), (-38651/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(131/420), (263/840)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (4234363/5000000), (17591/12500), (273347/100000)⟩,
   ⟨(28075817/50000000), (34005617/25000000), (2267683/100000000)⟩, (80452897/5000000), (140791/100000), (272333/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip262Hull0
#print axioms Sharp.UniformTail.Strip262Hull0.hull_noisy
