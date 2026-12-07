module

public import UniformTail.Multi274.Strip274Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip274Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip274Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(137/420), (55/168)⟩ ⟨(-147487/100000), (-18499/25000)⟩ (4561/50000) (2379/2500) (6781/20000) (28329/50000) (4561/50000) (7089/100000) (667805993419/560000000000),
      ⟨(144464467/10000000), (649779762981394337119103309/2956322673990000000000000000), (4855468750/21579531057), (50422595899206715687197528088993517768899/1990282635707296659079050000000000000000), (53056913359238455179937252320060757051771/1627488796699788399184500000000000000000)⟩⟩,
    slabs := [⟨⟨(-147487/100000), (-18499/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(137/420), (55/168)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (7603393/10000000), (70099/50000), (261911/100000)⟩,
   ⟨(58618303/100000000), (65793407/50000000), (1066823/50000000)⟩, (144464467/10000000), (140243/100000), (261243/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip274Hull0
#print axioms Sharp.UniformTail.Strip274Hull0.hull_noisy
