module

public import UniformTail.Multi251.Strip251Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip251Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip251Hull2.txt"
private theorem count : cells.length = 14 := by decide +kernel
private def lookup (i : Fin 14) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 14) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 14 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(251/840), (3/10)⟩ ⟨(-40369/50000), (-47/25000)⟩ (13889/100000) (23289/25000) (9723/25000) (63561/100000) (13889/100000) (1181/12500) (171854846200127286856723101181447798825043018808049/136217873790282441805138218957366441960050000000000),
      ⟨(211625363/10000000), (17412104167465197816176243/45825756950000000000000000), (750000/3451297), (8173072427416946508308293137441986517603/374619693083277352466500000000000000000), (2293056163854160456088245242383007419/71497818743355135437500000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-121201/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩]⟩,
      ⟨⟨(-121201/200000), (-40463/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(-40463/100000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨13, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(251/840), (3/10)⟩, ⟨(69820598821888108729/195220000000000000000), (4827202323/10000000000)⟩, (11138177/10000000), (18431/12500), (14373/5000)⟩,
   ⟨(49475017/100000000), (27092789/20000000), (840921/25000000)⟩, (211625363/10000000), (147529/100000), (286509/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip251Hull2
#print axioms Sharp.UniformTail.Strip251Hull2.hull_noisy
