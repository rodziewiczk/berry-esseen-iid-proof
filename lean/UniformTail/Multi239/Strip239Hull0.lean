module

public import UniformTail.Multi239.Strip239Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip239Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip239Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(239/840), (2/7)⟩ ⟨(-16351/10000), (-20601/25000)⟩ (319/3125) (3803/4000) (1871/5000) (63829/100000) (319/3125) (3313/50000) (44288487993932916901412177575246986162389993531/33942372440865719328546749060292702951000000000),
      ⟨(199518829/10000000), (152943601110309319513233701/316227766050000000000000000), (200000000/954863931), (28569177420938630292113090098442682531499/1293624393813615860965500000000000000000), (251886131760374632003376144471420296067/7403525738958006225750000000000000000)⟩⟩,
    slabs := [⟨⟨(-16351/10000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(239/840), (2/7)⟩, ⟨(69820598821888108729/195220000000000000000), (4814639277/10000000000)⟩, (10500991/10000000), (143927/100000), (59309/20000)⟩,
   ⟨(12868603/25000000), (29060049/20000000), (512981/20000000)⟩, (199518829/10000000), (143931/100000), (14777/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip239Hull0
#print axioms Sharp.UniformTail.Strip239Hull0.hull_noisy
