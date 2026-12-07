module

public import UniformTail.Multi242.Strip242Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip242Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip242Hull6.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(121/420), (81/280)⟩ ⟨(-13/1000), (61627/50000)⟩ (2201/20000) (47327/50000) (1172/3125) (31701/50000) (2201/20000) (7231/100000) (3449695829696346663685466325740776798232618814072187/2666829710662414258699268752370509187393550000000000),
      ⟨(201709909/10000000), (144848761108296085813233701/317401559580000000000000000), (1007437500/4765743577), (17778864737749428391328458349136727915957/804806746903350465911000000000000000000), (5075859205939211428255033288115164651/150958399103543225880000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (61627/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(121/420), (81/280)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (10616311/10000000), (36037/25000), (146649/50000)⟩,
   ⟨(10219311/20000000), (71469379/50000000), (2739927/100000000)⟩, (201709909/10000000), (14423/10000), (292477/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip242Hull6
#print axioms Sharp.UniformTail.Strip242Hull6.hull_noisy
