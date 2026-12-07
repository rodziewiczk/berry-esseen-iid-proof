module

public import UniformTail.Multi250.Strip250Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip250Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip250Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(25/84), (251/840)⟩ ⟨(-79047/50000), (-80737/100000)⟩ (9597/100000) (19043/20000) (35793/100000) (3067/5000) (9597/100000) (53/800) (177227981107434493011695386355216130922277470363/139839910696264556286032182648531925015000000000),
      ⟨(177587319/10000000), (101731479009667923956282119/262157982660000000000000000), (1847987500/8612390871), (46208244180417990240852903858242084060309/1989824903935508707557000000000000000000), (5583863897375172154267363492674537897073/165998405228032844103000000000000000000)⟩⟩,
    slabs := [⟨⟨(-79047/50000), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(25/84), (251/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (9346701/10000000), (17689/12500), (71143/25000)⟩,
   ⟨(53983933/100000000), (141033131/100000000), (470769/20000000)⟩, (177587319/10000000), (141519/100000), (283793/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip250Hull0
#print axioms Sharp.UniformTail.Strip250Hull0.hull_noisy
