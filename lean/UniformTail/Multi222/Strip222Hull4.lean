module

public import UniformTail.Multi222.Strip222Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip222Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip222Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/140), (223/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (1721/12500) (23409/25000) (39811/100000) (68513/100000) (1721/12500) (8167/100000) (11361/8000),
      ⟨(10529211/400000), (166067552613223526756282119/252908596710000000000000000), (8599437500/42519960063), (8579108309875190297878163117321562860357/421762653096123878714175000000000000000), (2720825684484105768825882960952896484449581/79341271302167395774291500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/140), (223/840)⟩, ⟨(284955195659619428909301/697648583605760000000000), (8968611613/20000000000)⟩, (554169/400000), (29433/20000), (316799/100000)⟩,
   ⟨(14709869466/30911050709), (9658257823/6423075472), (3582857/100000000)⟩, (10529211/400000), (14729/10000), (78919/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip222Hull4
#print axioms Sharp.UniformTail.Strip222Hull4.hull_noisy
