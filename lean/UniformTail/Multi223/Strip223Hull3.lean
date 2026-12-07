module

public import UniformTail.Multi223.Strip223Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip223Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip223Hull3.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(223/840), (4/15)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (2679/20000) (93833/100000) (41889/100000) (33733/50000) (2679/20000) (7921/100000) (47229170632953724251586168139338830263804199396901675387321/34648896315530925715222864160948931994794688539699750000000),
      ⟨(32116023/1250000), (256928156361345584745586187/397994974920000000000000000), (22000000/108585531), (46198528420707900953630485547931909326392918052933/2274651816317132811605719577718000000000000000000), (8913858399368478056878103871837601041633240967/259514838618581706859222194000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(223/840), (4/15)⟩, ⟨(72694968610474829089/195220000000000000000), (4767213923/10000000000)⟩, (1690317/1250000), (7599/5000), (313357/100000)⟩,
   ⟨(4367791633/8972264950), (149200723/100000000), (434941/12500000)⟩, (32116023/1250000), (3801/2500), (156403/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip223Hull3
#print axioms Sharp.UniformTail.Strip223Hull3.hull_noisy
