module

public import UniformTail.Multi255.Strip255Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip255Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip255Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/56), (32/105)⟩ ⟨(189/50000), (58681/50000)⟩ (324/3125) (9477/10000) (4469/12500) (30333/50000) (324/3125) (7319/100000) (3516073139727868067769614676387297688636186037682871/2810636428963284619888576269252534181354200000000000),
      ⟨(177737419/10000000), (1010828549776148658019103309/2899931033790000000000000000), (4672000000/21496430781), (4684394048272141033147627115420890302257/200382495878975717426437500000000000000), (10473890314843916453915001734852821902973/316297641832344897994500000000000000000)⟩⟩,
    slabs := [⟨⟨(189/50000), (58681/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/56), (32/105)⟩, ⟨(69820598821888108729/195220000000000000000), (9689869391/20000000000)⟩, (9354601/10000000), (141729/100000), (56003/20000)⟩,
   ⟨(13489649/25000000), (137900193/100000000), (1255259/50000000)⟩, (177737419/10000000), (35451/25000), (279259/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip255Hull2
#print axioms Sharp.UniformTail.Strip255Hull2.hull_noisy
