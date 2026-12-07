module

public import UniformTail.Multi211.Strip211Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip211Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip211Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(211/840), (53/210)⟩ ⟨(-16871/20000), (-879/25000)⟩ (2989/25000) (47287/50000) (38951/100000) (66551/100000) (2989/25000) (6629/100000) (6259706031561951117590839665994831163898560517658568573847670157/4421205594524329689243617382874732282353683464558268600000000000),
      ⟨(67830969/2500000), (2151974273891895506419103309/2736585464130000000000000000), (130015625/666825516), (22106027972621648446218086914373661411768417322791343/1111810638901078160776017099555099750000000000000000), (1447155006222550525638650538297322944455996847117451/40356602514800393555256367132291500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(211/840), (53/210)⟩, ⟨(46715259445482946395189/111012035347456000000000), (4444136143/10000000000)⟩, (3570051/2500000), (144997/100000), (40123/12500)⟩,
   ⟨(4111291434/8805754933), (3925171/2500000), (12606/390625)⟩, (67830969/2500000), (145097/100000), (80007/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip211Hull4
#print axioms Sharp.UniformTail.Strip211Hull4.hull_noisy
