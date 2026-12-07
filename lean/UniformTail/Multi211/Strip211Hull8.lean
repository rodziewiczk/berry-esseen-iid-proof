module

public import UniformTail.Multi211.Strip211Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip211Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip211Hull8.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(211/840), (53/210)⟩ ⟨(-1373/3125), (-879/25000)⟩ (13689/100000) (11729/12500) (40379/100000) (17247/25000) (13689/100000) (3783/50000) (11361/8000),
      ⟨(1780091/62500), (2151974273891895506419103309/2736585464130000000000000000), (2080250000/10619527401), (1215094507033582720845244764245392046924756748979175941428817/62706917497161454352228258556329286921766500000000000000000), (10238462994509688806755551250142390237126614519674911322305743/292032139814657543939022606677626777493612250000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(211/840), (53/210)⟩, ⟨(241729493761131127087/598674639737600000000), (441568529/1000000000)⟩, (93689/62500), (29577/20000), (81541/25000)⟩,
   ⟨(3902693041/8724690215), (218664043717/140892078928), (919439/25000000)⟩, (1780091/62500), (29597/20000), (324789/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip211Hull8
#print axioms Sharp.UniformTail.Strip211Hull8.hull_noisy
