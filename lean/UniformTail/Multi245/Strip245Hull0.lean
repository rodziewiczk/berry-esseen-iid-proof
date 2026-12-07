module

public import UniformTail.Multi245.Strip245Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip245Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip245Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(7/24), (41/140)⟩ ⟨(-161501/100000), (-80897/100000)⟩ (2539/25000) (4751/5000) (18397/50000) (62683/100000) (2539/25000) (1703/25000) (40922391130683043645263633657317043144508279612389/31875657776861816111227389074411921257600000000000),
      ⟨(189691079/10000000), (136974002451282852113233701/318551408770000000000000000), (28187500/132686561), (248843258201326973675160480155704715877/11015242377870665028500000000000000000), (6031957467214988793235353341167877489133/179099247831567678924050000000000000000)⟩⟩,
    slabs := [⟨⟨(-161501/100000), (-80897/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(7/24), (41/140)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (9983741/10000000), (35773/25000), (290553/100000)⟩,
   ⟨(52539657/100000000), (35651703/25000000), (628999/25000000)⟩, (189691079/10000000), (35777/25000), (144711/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip245Hull0
#print axioms Sharp.UniformTail.Strip245Hull0.hull_noisy
