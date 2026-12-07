module

public import UniformTail.Multi232.Strip232Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip232Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip232Hull4.txt"
private theorem count : cells.length = 11 := by decide +kernel
private def lookup (i : Fin 11) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 11) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 11 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/105), (233/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (13643/100000) (46753/50000) (37891/100000) (66673/100000) (13643/100000) (8533/100000) (484082811272632385909358153075811548115885344619854433237819360208873/364774451314967796358415659757222375763189249541371689328900000000000),
      ⟨(242125949/10000000), (1554186897110061783319103309/2820548484180000000000000000), (4419718750/21287450583), (1215914837716559321194718865857407919210630831804572297763/58133908278975647569341521837087912877000000000000000000), (806756439724379554344614274651839574932479794296631053765299/24125355870451124598676094814160929911469000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/105), (233/840)⟩, ⟨(7570696161468772625729/18177600000000000000000), (905775561/2000000000)⟩, (12743471/10000000), (71821/50000), (306327/100000)⟩,
   ⟨(4193571851/8888272286), (105155549971/72462044880), (1729137/50000000)⟩, (242125949/10000000), (143771/100000), (304911/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip232Hull4
#print axioms Sharp.UniformTail.Strip232Hull4.hull_noisy
