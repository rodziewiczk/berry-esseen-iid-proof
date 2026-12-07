module

public import UniformTail.Multi214.Strip214Hull10Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull10
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull10.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (3341/25000) (46971/50000) (39581/100000) (13829/20000) (3341/25000) (3769/50000) (11361/8000),
      ⟨(3450533/125000), (2060633880893776403119103309/2749289681250000000000000000), (8398437500/42529321611), (274017872354943169360691970547920829735204689500442109537037/13875912355556659728247732278382742662106250000000000000000), (117611857059325177940798833167587362010224318794106343142221/3359084697757141844903327244091585337943750000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (181607/125000), (146381/100000), (324199/100000)⟩,
   ⟨(3929524145/8645055482), (218664043717/140892078928), (3561629/100000000)⟩, (3450533/125000), (146399/100000), (40379/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull10
#print axioms Sharp.UniformTail.Strip214Hull10.hull_noisy
