module

public import UniformTail.Multi200.Strip200Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip200Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip200Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(5/21), (67/280)⟩ ⟨(-3517/100000), (136433/100000)⟩ (5133/50000) (47753/50000) (1257/3125) (4211/6250) (5133/50000) (1317/25000) (46528678133555918655474151518662996905881072163/31635953620576124380142028701286762584375000000),
      ⟨(140733133/5000000), (92734641177160452537744567/99551075680000000000000000), (891937500/4758746573), (293581649598946434247718026347941156783/15391083806723158744000000000000000000), (27780913284550040115380465821729266298671/747228095633588465624000000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (136433/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(5/21), (67/280)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (7407007/5000000), (147853/100000), (332553/100000)⟩,
   ⟨(22346611/50000000), (5166089/3125000), (2882723/100000000)⟩, (140733133/5000000), (4622/3125), (331337/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip200Hull1
#print axioms Sharp.UniformTail.Strip200Hull1.hull_noisy
