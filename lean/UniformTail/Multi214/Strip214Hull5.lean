module

public import UniformTail.Multi214.Strip214Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull5.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-16871/20000), (-879/25000)⟩ (5587/50000) (47401/50000) (35801/100000) (16069/25000) (5587/50000) (6367/100000) (47391784244829349524989478952672212291501990147438538264180011/33764526993451900153563560164589348552321790513300640000000000),
      ⟨(259287547/10000000), (2060633880893776403119103309/2749289681250000000000000000), (8398437500/42778962891), (211028293709074375959772251028683428452011190708129/10276177771952946556927743480806250000000000000000), (3973399287254262607810573027862556476831294591/110243405688564782230806037500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(1239025825575897012889/2908416000000000000000), (4444136143/10000000000)⟩, (13646713/10000000), (69099/50000), (19631/6250)⟩,
   ⟨(4193571851/8888272286), (39044389/25000000), (2995549/100000000)⟩, (259287547/10000000), (17287/12500), (312989/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull5
#print axioms Sharp.UniformTail.Strip214Hull5.hull_noisy
