module

public import UniformTail.Multi277.Strip277Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip277Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip277Hull1.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(277/840), (139/420)⟩ ⟨(281/5000), (13573/12500)⟩ (1881/20000) (11871/12500) (33731/100000) (56171/100000) (1881/20000) (7407/100000) (20720593169/17500000000),
      ⟨(144396827/10000000), (600034744188275233819103309/2964502488150000000000000000), (9764750000/43135713369), (83631821912578229547323479264850706676663/3279702046667310064733625000000000000000), (263682657416172839107301810400533277413981/8143910846776734481793250000000000000000)⟩⟩,
    slabs := [⟨⟨(281/5000), (13573/12500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(277/840), (139/420)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (7599833/10000000), (70057/50000), (259201/100000)⟩,
   ⟨(58787181/100000000), (65017191/50000000), (2186591/100000000)⟩, (144396827/10000000), (140203/100000), (258677/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip277Hull1
#print axioms Sharp.UniformTail.Strip277Hull1.hull_noisy
