module

public import UniformTail.Multi232.Strip232Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip232Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip232Hull6.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/105), (233/840)⟩ ⟨(-981/50000), (128073/100000)⟩ (5733/50000) (47297/50000) (39137/100000) (3277/5000) (5733/50000) (7113/100000) (639198071196977555713734440694126974348523476901/480812554605876081169690771570604638300000000000),
      ⟨(55497081/2500000), (1554186897110061783319103309/2820548484180000000000000000), (8839437500/42811093269), (341376913770172017630480447815129293193/16161991144841775487800000000000000000), (5424738412165564131084655782928143366885671/159324660757647586988409000000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (128073/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/105), (233/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (2920899/2500000), (73407/50000), (304489/100000)⟩,
   ⟨(48950503/100000000), (36779107/25000000), (2922691/100000000)⟩, (55497081/2500000), (146911/100000), (303263/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip232Hull6
#print axioms Sharp.UniformTail.Strip232Hull6.hull_noisy
