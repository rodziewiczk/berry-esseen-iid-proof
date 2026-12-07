module

public import UniformTail.Multi200.Strip200Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip200Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip200Hull0.txt"
private theorem count : cells.length = 20 := by decide +kernel
private def lookup (i : Fin 20) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 20) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 20 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(5/21), (67/280)⟩ ⟨(-20649/12500), (-879/25000)⟩ (5903/50000) (2964/3125) (10321/25000) (6839/10000) (5903/50000) (6031/100000) (30551596268534214978514135089236388002742975935565041121/20819625974724936840667746159560790340070911253710937500),
      ⟨(18409879/625000), (92734641177160452537744567/99551075680000000000000000), (891937500/4738268101), (15228069284370239517745551476707320934451866517/812287879279617848665686856000000000000000000), (398142523162367102025945442326478485556491730947/10848169824962416569731787179200000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨18, by decide⟩]⟩,
      ⟨⟨(-42177/50000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨19, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(5/21), (67/280)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (968941/625000), (15011/10000), (166683/50000)⟩,
   ⟨(3769184337/8645055482), (163440177/100000000), (3300651/100000000)⟩, (18409879/625000), (150029/100000), (2081/625)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip200Hull0
#print axioms Sharp.UniformTail.Strip200Hull0.hull_noisy
