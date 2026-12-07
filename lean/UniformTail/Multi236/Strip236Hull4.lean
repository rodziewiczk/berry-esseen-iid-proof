module

public import UniformTail.Multi236.Strip236Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip236Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip236Hull4.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(59/210), (79/280)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (2691/20000) (11689/12500) (36163/100000) (65827/100000) (2691/20000) (861/10000) (42083/32000),
      ⟨(5868131/250000), (161258522457322553213233701/315029760500000000000000000), (992437500/4734473443), (323847425435602534993163888185922481636852475057/15120493866674427937407867492600000000000000000), (3641951592310365604241251558366780434554286380239/108811631176516737766562265819000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(59/210), (79/280)⟩, ⟨(7570696161468772625729/18177600000000000000000), (905775561/2000000000)⟩, (308849/250000), (70201/50000), (301601/100000)⟩,
   ⟨(47255577/100000000), (105155549971/72462044880), (3378093/100000000)⟩, (5868131/250000), (2807/2000), (300567/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip236Hull4
#print axioms Sharp.UniformTail.Strip236Hull4.hull_noisy
