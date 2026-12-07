module

public import UniformTail.Multi235.Strip235Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip235Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip235Hull6.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(47/168), (59/210)⟩ ⟨(-13/1000), (126357/100000)⟩ (11237/100000) (23663/25000) (19249/50000) (64807/100000) (11237/100000) (887/12500) (101025839441603502007325109437098389669476723051/76624665288315378731443050703419034375000000000),
      ⟨(21496049/1000000), (1476711628846942680019103309/2831624975340000000000000000), (1113625000/5355711711), (3502841841751560170580253746442013/163362498571883307840000000000000), (451179996791403110450360555963575465702877/13286441106951046252701000000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (126357/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(47/168), (59/210)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (1131371/1000000), (145757/100000), (150419/50000)⟩,
   ⟨(2484429/5000000), (145944479/100000000), (355529/12500000)⟩, (21496049/1000000), (72889/50000), (9369/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip235Hull6
#print axioms Sharp.UniformTail.Strip235Hull6.hull_noisy
