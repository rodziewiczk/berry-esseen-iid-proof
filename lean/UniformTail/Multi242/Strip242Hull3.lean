module

public import UniformTail.Multi242.Strip242Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip242Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip242Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(121/420), (81/280)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (12533/100000) (23479/25000) (38627/100000) (63913/100000) (12533/100000) (4131/50000) (155499407868919059337534833711829460511916371748621730413/120251692238520933140306897698005616266933396137500000000),
      ⟨(216493961/10000000), (144848761108296085813233701/317401559580000000000000000), (100743750/474768497), (9620135379081674651224551815840449301354671691/437777859684389800911932961000000000000000000), (40419774842883997889502225590643301223565306640109/1212448741889211272279359115037000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(121/420), (81/280)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9521936877/20000000000)⟩, (11394419/10000000), (146297/100000), (11741/4000)⟩,
   ⟨(1587409364/3048255645), (17632891/12500000), (310847/10000000)⟩, (216493961/10000000), (29279/20000), (36629/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip242Hull3
#print axioms Sharp.UniformTail.Strip242Hull3.hull_noisy
