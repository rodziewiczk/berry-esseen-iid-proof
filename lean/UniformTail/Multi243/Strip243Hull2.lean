module

public import UniformTail.Multi243.Strip243Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip243Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip243Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(81/280), (61/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (1287/10000) (23433/25000) (38897/100000) (32177/50000) (1287/10000) (4313/50000) (12961/9600),
      ⟨(2746773/125000), (1279794492658625071219103309/2860087411440000000000000000), (9089000000/42696754317), (8044015029488403765877843881175465578385608432963131/360976854806160208831849640814276000000000000000000), (6145384509049210720288937307199275934823285737495171/184826691166489505973142866786468000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(81/280), (61/210)⟩, ⟨(69820598821888108729/195220000000000000000), (9614598189/20000000000)⟩, (144567/125000), (146973/100000), (294421/100000)⟩,
   ⟨(78457812887/144627851248), (66973219843/47668123524), (3181963/100000000)⟩, (2746773/125000), (29401/20000), (293263/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip243Hull2
#print axioms Sharp.UniformTail.Strip243Hull2.hull_noisy
