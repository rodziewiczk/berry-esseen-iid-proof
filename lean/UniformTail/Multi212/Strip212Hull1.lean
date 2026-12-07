module

public import UniformTail.Multi212.Strip212Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-16871/20000), (-879/25000)⟩ (5617/50000) (94887/100000) (9997/25000) (32959/50000) (5617/50000) (253/4000) (11361/8000),
      ⟨(264865111/10000000), (235700821653428422813233701/304538585470000000000000000), (84312500/431960823), (73539587663212505160428076890680345369372975671521/3592619814209649834006242246718500000000000000000), (93924142457607807350920273739794112844292542050907/2583372750082972956511198852835187500000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(89755364458495395885507/223508800000000000000000), (9117622271/20000000000)⟩, (13940269/10000000), (73849/50000), (79539/25000)⟩,
   ⟨(73323530411/143497785808), (157362649/100000000), (3029203/100000000)⟩, (264865111/10000000), (36909/25000), (79539/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull1
#print axioms Sharp.UniformTail.Strip212Hull1.hull_noisy
