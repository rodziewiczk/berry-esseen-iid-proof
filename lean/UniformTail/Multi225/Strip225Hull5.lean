module

public import UniformTail.Multi225.Strip225Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip225Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip225Hull5.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(15/56), (113/420)⟩ ⟨(-981/50000), (131383/100000)⟩ (2921/25000) (23651/25000) (20157/50000) (2094/3125) (2921/25000) (6957/100000) (1422789678659114436436350488410802185832606238814507/1048975180877608973787969209692998293040075000000000),
      ⟨(47308081/2000000), (1742665370132339691019103309/2793828019500000000000000000), (8672750000/42762840813), (13986335745034786317172922795906643907201/682686208882076962857000000000000000000), (5181554571984955224792522034244384573699/150590623099592478999000000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (131383/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(15/56), (113/420)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (2489899/2000000), (931/625), (62513/20000)⟩,
   ⟨(47563399/100000000), (1878889/1250000), (3032107/100000000)⟩, (47308081/2000000), (37249/25000), (3111/1000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip225Hull5
#print axioms Sharp.UniformTail.Strip225Hull5.hull_noisy
