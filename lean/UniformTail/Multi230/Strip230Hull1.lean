module

public import UniformTail.Multi230.Strip230Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip230Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip230Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(23/84), (11/40)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (5141/50000) (47559/50000) (37759/100000) (15969/25000) (5141/50000) (3193/50000) (13489155090603978091557851632469576343255492819543842511047/10074241236937533640241401745969671575202783824000000000000),
      ⟨(54437451/2500000), (25506944169478431516176243/44651427750000000000000000), (996875/4867877), (3525307638727161711615635902723762699/162063122524934917387500000000000000), (3372813431134444626806193665523204859/96289489097243315500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(23/84), (11/40)⟩, ⟨(208638687300923246667/531884000000000000000), (9595314011/20000000000)⟩, (2865129/2500000), (8993/6250), (3767/1250)⟩,
   ⟨(465901586/893028555), (149407519/100000000), (132123/5000000)⟩, (54437451/2500000), (28789/20000), (3767/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip230Hull1
#print axioms Sharp.UniformTail.Strip230Hull1.hull_noisy
