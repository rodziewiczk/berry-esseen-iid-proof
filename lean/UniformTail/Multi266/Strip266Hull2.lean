module

public import UniformTail.Multi266.Strip266Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip266Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip266Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/60), (89/280)⟩ ⟨(2709/100000), (112899/100000)⟩ (1239/12500) (94847/100000) (8651/25000) (58399/100000) (1239/12500) (7401/100000) (1702789054383/1400000000000),
      ⟨(160366821/10000000), (88012969512190216213233701/325950533090000000000000000), (265609375/1196220732), (6654292190771068989225901965535874100229/272345998839881576655500000000000000000), (295448026303075136666315753372182701392451/9028905437223422579260250000000000000000)⟩⟩,
    slabs := [⟨⟨(2709/100000), (112899/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/60), (89/280)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (8440359/10000000), (28127/20000), (269259/100000)⟩,
   ⟨(14081147/25000000), (66908999/50000000), (146833/6250000)⟩, (160366821/10000000), (70319/50000), (33587/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip266Hull2
#print axioms Sharp.UniformTail.Strip266Hull2.hull_noisy
