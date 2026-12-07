module

public import UniformTail.Multi212.Strip212Hull10Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull10
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull10.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-3517/100000), (77321/100000)⟩ (2459/20000) (3781/4000) (42509/100000) (34399/50000) (2459/20000) (6733/100000) (250091277824494825695452537011762506674345541532559771/177346803271620208360666216638821176329779200000000000),
      ⟨(67094149/2500000), (235700821653428422813233701/304538585470000000000000000), (12203125/62342406), (6927609706206801677943704304516754656273/358630744263337602773500000000000000000), (149005571000162925872559966359775111032481/4223946956029583972913500000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (77321/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (3531271/2500000), (153143/100000), (324993/100000)⟩,
   ⟨(699079/1562500), (156319273/100000000), (413207/12500000)⟩, (67094149/2500000), (49/32), (81053/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull10
#print axioms Sharp.UniformTail.Strip212Hull10.hull_noisy
