module

public import UniformTail.Multi255.Strip255Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip255Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip255Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/56), (32/105)⟩ ⟨(-155409/100000), (-79887/100000)⟩ (2339/25000) (95267/100000) (17577/50000) (60207/100000) (2339/25000) (6637/100000) (88706622785524217373471546054804953237742422851243/70888062885794507591856501005322224009850000000000),
      ⟨(10539737/625000), (1010828549776148658019103309/2899931033790000000000000000), (1168000000/5387304951), (56242603103538839011383998763538613962571/2369875579689643408519500000000000000000), (375970904362604408513594477477507934779/11237828063445303190500000000000000000)⟩⟩,
    slabs := [⟨⟨(-155409/100000), (-79887/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/56), (32/105)⟩, ⟨(69820598821888108729/195220000000000000000), (9689869391/20000000000)⟩, (554723/625000), (4397/3125), (1747/625)⟩,
   ⟨(55093697/100000000), (139138299/100000000), (283889/12500000)⟩, (10539737/625000), (70347/50000), (55723/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip255Hull0
#print axioms Sharp.UniformTail.Strip255Hull0.hull_noisy
