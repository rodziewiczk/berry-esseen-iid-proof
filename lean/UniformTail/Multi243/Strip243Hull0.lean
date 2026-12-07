module

public import UniformTail.Multi243.Strip243Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip243Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip243Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(81/280), (61/210)⟩ ⟨(-32263/20000), (-20601/25000)⟩ (1947/20000) (95241/100000) (18307/50000) (12541/20000) (1947/20000) (259/4000) (27487126267574763342612754443119662725362394719649073/21291453371116332723667110049469239785941012500000000),
      ⟨(47280341/2500000), (1279794492658625071219103309/2860087411440000000000000000), (1817800000/8606066049), (81119851775635135174509111048998467974809/3591120486047401486284000000000000000000), (679274633291254403319430130446322161062803/20002034902707342298212000000000000000000)⟩⟩,
    slabs := [⟨⟨(-32263/20000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(81/280), (61/210)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (2488439/2500000), (142521/100000), (291959/100000)⟩,
   ⟨(13163523/25000000), (28803027/20000000), (485111/20000000)⟩, (47280341/2500000), (142609/100000), (145409/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip243Hull0
#print axioms Sharp.UniformTail.Strip243Hull0.hull_noisy
