module

public import UniformTail.Multi242.Strip242Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip242Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip242Hull4.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(121/420), (81/280)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (3333/25000) (9347/10000) (36141/100000) (16191/25000) (3333/25000) (8819/100000) (246240090736447158408681984579704452384094216365704118717483613277621/190654359825831571196157479200660236641869449751021761280587500000000),
      ⟨(223522137/10000000), (144848761108296085813233701/317401559580000000000000000), (83953125/394857827), (15252348786066525695692598336052818931349555980081740902447/699020095057119200173606900622178328397000000000000000000), (2714834548263319938774746743127560292135966989136381148253/82303739701931642996407175989930095629400000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-10463/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩,
      ⟨⟨(-10463/25000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(121/420), (81/280)⟩, ⟨(7570696161468772625729/18177600000000000000000), (1828953387/4000000000)⟩, (11764323/10000000), (140851/100000), (295921/100000)⟩,
   ⟨(4308666373/8888272286), (207168585607/146316270960), (825031/25000000)⟩, (223522137/10000000), (140857/100000), (147293/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip242Hull4
#print axioms Sharp.UniformTail.Strip242Hull4.hull_noisy
