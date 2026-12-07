module

public import UniformTail.Multi207.Strip207Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip207Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip207Hull3.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(69/280), (26/105)⟩ ⟨(-16871/20000), (-879/25000)⟩ (13119/100000) (94163/100000) (20973/50000) (68743/100000) (13119/100000) (7079/100000) (7763947200835859557523884938552045514483065184167612562321/5421074174896527819189714069329920910564017660881250000000),
      ⟨(144922519/5000000), (2276842603386054310819103309/2719264607010000000000000000), (63200000/327107781), (867371867983444451070354251092787345690242825741/45040740369172799168857839081630000000000000000), (102433450343703171763032400665155890765940100236513/2870248498819465240206909998159250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-256581/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩,
      ⟨⟨(-256581/400000), (-87871/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-87871/200000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(69/280), (26/105)⟩, ⟨(241729493761131127087/598674639737600000000), (4444136143/10000000000)⟩, (7627501/5000000), (75749/50000), (164477/50000)⟩,
   ⟨(1985666846/4322527741), (157869231/100000000), (357367/10000000)⟩, (144922519/5000000), (151491/100000), (8189/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip207Hull3
#print axioms Sharp.UniformTail.Strip207Hull3.hull_noisy
