module

public import UniformTail.Multi228.Strip228Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip228Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip228Hull6.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/70), (229/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (3337/25000) (3749/4000) (18923/50000) (33567/50000) (3337/25000) (1021/12500) (132971/96000),
      ⟨(61992383/2500000), (150960763056747326156282119/255039192450000000000000000), (8744937500/42591140991), (124381133256572553834118467540123424772693868300721/5967037430025411164564913686162250000000000000000), (5451214981693700422976700717561161732462795128037/160015124684502346368303222858637500000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/70), (229/840)⟩, ⟨(76144212356778893521/195220000000000000000), (9001370351/20000000000)⟩, (3262757/2500000), (143381/100000), (154973/50000)⟩,
   ⟨(2946147131/6234291371), (53615728803/36005481404), (3421449/100000000)⟩, (61992383/2500000), (143423/100000), (154341/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip228Hull6
#print axioms Sharp.UniformTail.Strip228Hull6.hull_noisy
