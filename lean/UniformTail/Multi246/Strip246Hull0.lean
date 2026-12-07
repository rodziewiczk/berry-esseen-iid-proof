module

public import UniformTail.Multi246.Strip246Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip246Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip246Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/140), (247/840)⟩ ⟨(-1289/800), (-80737/100000)⟩ (5043/50000) (95039/100000) (1144/3125) (62447/100000) (5043/50000) (3401/50000) (1212479314849656065303153919864331662599454689976017/946914376970583265417069238335068142077420000000000),
      ⟨(9380357/500000), (1209581908780505967919103309/2870364741930000000000000000), (2288609375/10750117203), (1076124149070130465713504188248264367339/47403775069462331820562500000000000000), (54213805201637163443731952653367399027111/1610593975061636989760700000000000000000)⟩⟩,
    slabs := [⟨⟨(-1289/800), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/140), (247/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (493703/500000), (71409/50000), (36163/12500)⟩,
   ⟨(41236/78125), (568949/400000), (623317/25000000)⟩, (9380357/500000), (142811/100000), (144171/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip246Hull0
#print axioms Sharp.UniformTail.Strip246Hull0.hull_noisy
