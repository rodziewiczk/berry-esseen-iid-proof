module

public import UniformTail.Multi198.Strip198Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip198Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip198Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(33/140), (199/840)⟩ ⟨(-3517/100000), (67811/50000)⟩ (9811/100000) (9571/10000) (9877/25000) (6683/10000) (9811/100000) (199/4000) (634728397949997627434042713256906648604095650525691/428330775280837736678769516062916064303462500000000),
      ⟨(283038573/10000000), (2570671103430411620719103309/2678655213360000000000000000), (3986218750/21437705457), (833817242546697460734671324602476605177407/43687318298841053691204000000000000000000), (35390952572574071638864983016681747899547/940323876773389658004000000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (67811/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(33/140), (199/840)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (14896767/10000000), (146213/100000), (332553/100000)⟩,
   ⟨(699887/1562500), (3339989/2000000), (1388423/50000000)⟩, (283038573/10000000), (146283/100000), (66389/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip198Hull1
#print axioms Sharp.UniformTail.Strip198Hull1.hull_noisy
