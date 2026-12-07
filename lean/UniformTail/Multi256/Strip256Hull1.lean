module

public import UniformTail.Multi256.Strip256Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip256Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip256Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(32/105), (257/840)⟩ ⟨(-19749/25000), (973/100000)⟩ (13053/100000) (46733/50000) (7551/20000) (62157/100000) (13053/100000) (9151/100000) (124503735410338373855783730055245109462882331179767/99868897849987506552891030576348990869637500000000),
      ⟨(198583117/10000000), (989845249945108956919103309/2903100713100000000000000000), (2341109375/10679503842), (7989511827999000524231282446107919269571/355533789128910298053000000000000000000), (267016202875680569264366045507071732452809/8330352553070219737191000000000000000000)⟩⟩,
    slabs := [⟨⟨(-19749/25000), (973/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(32/105), (257/840)⟩, ⟨(20547733671374782980027/53188400000000000000000), (9689869391/20000000000)⟩, (10451743/10000000), (145689/100000), (282219/100000)⟩,
   ⟨(3199609/6250000), (67133513/50000000), (391719/12500000)⟩, (198583117/10000000), (4554/3125), (280991/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip256Hull1
#print axioms Sharp.UniformTail.Strip256Hull1.hull_noisy
