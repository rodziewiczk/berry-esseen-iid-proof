module

public import UniformTail.Multi231.Strip231Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip231Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip231Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/40), (29/105)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (5251/50000) (2969/3125) (379/1000) (63977/100000) (5251/50000) (3279/50000) (55304484756204077197376943046746792792322294850192053614019643/41430586005620742126586197435555292881567276076588575000000000),
      ⟨(54437451/2500000), (1580452149221101484419103309/2816806703130000000000000000), (4408000000/21456788409), (123550161273225539075197499762158434921931/5682102042242524887670500000000000000000), (41972328738200069190459510266368610749093/1205459240086151889353156250000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/40), (29/105)⟩, ⟨(208638687300923246667/531884000000000000000), (9595314011/20000000000)⟩, (2865129/2500000), (5769/4000), (3767/1250)⟩,
   ⟨(2326825849/4471121751), (74332321/50000000), (1345151/50000000)⟩, (54437451/2500000), (14429/10000), (75211/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip231Hull1
#print axioms Sharp.UniformTail.Strip231Hull1.hull_noisy
