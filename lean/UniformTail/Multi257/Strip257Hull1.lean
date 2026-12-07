module

public import UniformTail.Multi257.Strip257Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip257Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip257Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(257/840), (43/140)⟩ ⟨(-9793/12500), (44/3125)⟩ (521/4000) (46731/50000) (37643/100000) (30971/50000) (521/4000) (9179/100000) (52945534615280083380756093064063843244894240527983541/42572200826215417152194014336362715277190650000000000),
      ⟨(197108831/10000000), (107675781273229917313233701/322916397860000000000000000), (521375000/2373541037), (851444016524308343043880286727254305543813/37745568231983524281677000000000000000000), (21172929441172970231511421461650892794871/661453611852635273623000000000000000000)⟩⟩,
    slabs := [⟨⟨(-9793/12500), (44/3125)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(257/840), (43/140)⟩, ⟨(207323360697569219403/518440000000000000000), (9705132011/20000000000)⟩, (10374149/10000000), (145549/100000), (140607/50000)⟩,
   ⟨(51386787/100000000), (66933989/50000000), (1560387/50000000)⟩, (197108831/10000000), (29119/20000), (139997/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip257Hull1
#print axioms Sharp.UniformTail.Strip257Hull1.hull_noisy
