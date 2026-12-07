module

public import UniformTail.Multi274.Strip274Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip274Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip274Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(137/420), (55/168)⟩ ⟨(861/20000), (109733/100000)⟩ (597/6250) (94929/100000) (16967/50000) (11361/20000) (597/6250) (3707/50000) (667805993419/560000000000),
      ⟨(29729281/2000000), (649779762981394337119103309/2956322673990000000000000000), (2427734375/10778929497), (627602155908966096145320191093297529156053/24899996833890228511681500000000000000000), (13209753159181921350038443693451131266011/406808588361829202356500000000000000000)⟩⟩,
    slabs := [⟨⟨(861/20000), (109733/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(137/420), (55/168)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (1564699/2000000), (5609/4000), (261821/100000)⟩,
   ⟨(11620497/20000000), (26206869/20000000), (557983/25000000)⟩, (29729281/2000000), (140233/100000), (261421/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip274Hull2
#print axioms Sharp.UniformTail.Strip274Hull2.hull_noisy
