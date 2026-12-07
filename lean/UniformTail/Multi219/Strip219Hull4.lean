module

public import UniformTail.Multi219.Strip219Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip219Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip219Hull4.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(73/280), (11/42)⟩ ⟨(-83667/100000), (-107/5000)⟩ (13621/100000) (18757/20000) (10693/25000) (8601/12500) (13621/100000) (3961/50000) (11361/8000),
      ⟨(3347971/125000), (1912801519463577897619103309/2769927797070000000000000000), (2131250000/10630782603), (35134879120831686156070837206252976670170297227481/1747024771162064543732569036711500000000000000000), (1211588425802270315578479982396120897588002499403993/35038278096769594560266432828248500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(73/280), (11/42)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (176209/125000), (15371/10000), (31871/10000)⟩,
   ⟨(70409835131/143497785808), (943413/625000), (893917/25000000)⟩, (3347971/125000), (76877/50000), (318521/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip219Hull4
#print axioms Sharp.UniformTail.Strip219Hull4.hull_noisy
