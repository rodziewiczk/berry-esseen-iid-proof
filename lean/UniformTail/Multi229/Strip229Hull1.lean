module

public import UniformTail.Multi229.Strip229Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip229Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip229Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(229/840), (23/84)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (251/2500) (2976/3125) (4673/12500) (12707/20000) (251/2500) (6211/100000) (1070427957127705154452707397158684501178541641017147666980903/796939610019139345336023951302624836251658807539744000000000),
      ⟨(54437451/2500000), (1633642897478180886619103309/2809248120630000000000000000), (438437500/2147920929), (20478461007337148652010782633857004167929/939030638677050482506125000000000000000), (88973247659698197337587802523744569364951/2523964461648640139067750000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(229/840), (23/84)⟩, ⟨(208638687300923246667/531884000000000000000), (9595314011/20000000000)⟩, (2865129/2500000), (143141/100000), (3767/1250)⟩,
   ⟨(4675813097/8918248002), (75083301/50000000), (129431/5000000)⟩, (54437451/2500000), (35771/25000), (3767/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip229Hull1
#print axioms Sharp.UniformTail.Strip229Hull1.hull_noisy
