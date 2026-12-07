module

public import UniformTail.Multi241.Strip241Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip241Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip241Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(241/840), (121/420)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (5591/50000) (23639/25000) (4679/12500) (62923/100000) (5591/50000) (1471/20000) (1206412514672827874292856176924735890292907740487382152472723/929803820240405679926038812493238375900671737561900000000000),
      ⟨(206619851/10000000), (120700298966882224856282119/259374247020000000000000000), (9044750000/42869940309), (105393008863212494695208854691718993819943/4725246309326124269457000000000000000000), (446514923978548287911074219832288449145473/13167949576633227384393000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(241/840), (121/420)⟩, ⟨(207323360697569219403/518440000000000000000), (9642064131/20000000000)⟩, (10874729/10000000), (143827/100000), (292303/100000)⟩,
   ⟨(341728367/646965242), (143122999/100000000), (2789251/100000000)⟩, (206619851/10000000), (143953/100000), (291977/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip241Hull1
#print axioms Sharp.UniformTail.Strip241Hull1.hull_noisy
