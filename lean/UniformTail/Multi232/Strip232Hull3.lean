module

public import UniformTail.Multi232.Strip232Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip232Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip232Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/105), (233/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (12641/100000) (47011/50000) (39871/100000) (65507/100000) (12641/100000) (3947/50000) (8986386310339238590100784367352120960363955044855739300763/6761244646158983025808648948409081859557546610900000000000),
      ⟨(46860897/2000000), (1554186897110061783319103309/2820548484180000000000000000), (8839437500/42683296761), (7512494051287758917565165498232313177286162901/353784717244775979163683423000000000000000000), (60101150762129671442974359930110919335041464854989/1767347254576149265062315171207000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/105), (233/840)⟩, ⟨(86075734316437531965363/223508800000000000000000), (9487800821/20000000000)⟩, (2466363/2000000), (148263/100000), (60617/20000)⟩,
   ⟨(1536163643/3019251870), (145638621/100000000), (3212479/100000000)⟩, (46860897/2000000), (29661/20000), (151369/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip232Hull3
#print axioms Sharp.UniformTail.Strip232Hull3.hull_noisy
