module

public import UniformTail.Multi235.Strip235Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip235Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip235Hull5.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(47/168), (59/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13487/100000) (11697/12500) (20187/50000) (2066/3125) (13487/100000) (4309/50000) (11361/8000),
      ⟨(9483717/400000), (1476711628846942680019103309/2831624975340000000000000000), (2227250000/10650759021), (5383715586692628077849095715930035088093/251598690047058517039800000000000000000), (1084909818021012258294569887992569406721/32397158141562515138040000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(47/168), (59/210)⟩, ⟨(69820598821888108729/195220000000000000000), (9560506209/20000000000)⟩, (499143/400000), (4668/3125), (302679/100000)⟩,
   ⟨(14000687885/26967856908), (71587853/50000000), (848619/25000000)⟩, (9483717/400000), (74733/50000), (75453/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip235Hull5
#print axioms Sharp.UniformTail.Strip235Hull5.hull_noisy
