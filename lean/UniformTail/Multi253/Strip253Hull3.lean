module

public import UniformTail.Multi253.Strip253Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip253Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip253Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(253/840), (127/420)⟩ ⟨(-189/100000), (118173/100000)⟩ (5221/50000) (47381/50000) (17973/50000) (61077/100000) (5221/50000) (1823/25000) (1516420858541390860188741385153332659704187476051403/1206125709974915098479629343229628229082350000000000),
      ⟨(181039847/10000000), (1053455393473228060219103309/2893522939650000000000000000), (9302750000/42980269689), (8040838066499433989864195621530854860549/346762477020968249634750000000000000000), (5474447163495691908257349405902297911607/164857042237078614706500000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (118173/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(253/840), (127/420)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (9528413/10000000), (4437/3125), (70461/25000)⟩,
   ⟨(1673147/3125000), (27735761/20000000), (2539071/100000000)⟩, (181039847/10000000), (71001/50000), (17577/6250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip253Hull3
#print axioms Sharp.UniformTail.Strip253Hull3.hull_noisy
