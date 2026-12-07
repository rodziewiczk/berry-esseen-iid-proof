module

public import UniformTail.Multi229.Strip229Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip229Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip229Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(229/840), (23/84)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (12321/100000) (4711/5000) (7973/20000) (65363/100000) (12321/100000) (7529/100000) (1374157912750204469399603260381089035798707814703095994072893/1025025762253828699086301384491044360625683584946814000000000),
      ⟨(236478921/10000000), (1633642897478180886619103309/2809248120630000000000000000), (8768750000/42707241297), (18981958560256087020116692305389710381957103424941/904060329743162310555768427723500000000000000000), (213158722600510330981464711787031273767823103067/6203716113401417722086361630125000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(229/840), (23/84)⟩, ⟨(86075734316437531965363/223508800000000000000000), (9487800821/20000000000)⟩, (12446259/10000000), (18521/12500), (30451/10000)⟩,
   ⟨(2262301796/4528877805), (147489531/100000000), (3158183/100000000)⟩, (236478921/10000000), (7407/5000), (30451/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip229Hull3
#print axioms Sharp.UniformTail.Strip229Hull3.hull_noisy
