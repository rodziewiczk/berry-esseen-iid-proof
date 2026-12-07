module

public import UniformTail.Multi252.Strip252Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip252Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip252Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(3/10), (253/840)⟩ ⟨(-1567/1000), (-80737/100000)⟩ (1877/20000) (9529/10000) (7089/20000) (15193/25000) (1877/20000) (3279/50000) (10823025126378458354772255947188021068675176531/8583331852821005324236941490344658396875000000),
      ⟨(172935891/10000000), (913423056363014240712917/2455636680000000000000000), (4640968750/21544436277), (457818244872612329189079221255427697/19502994380984058000000000000000000), (417471819205644454223306196855574310159/12426809546591000862000000000000000000)⟩⟩,
    slabs := [⟨⟨(-1567/1000), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(3/10), (253/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (9101889/10000000), (28191/20000), (141289/50000)⟩,
   ⟨(3409559/6250000), (140406743/100000000), (1146403/50000000)⟩, (172935891/10000000), (28201/20000), (281501/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip252Hull0
#print axioms Sharp.UniformTail.Strip252Hull0.hull_noisy
