module

public import UniformTail.Multi233.Strip233Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip233Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip233Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(233/840), (39/140)⟩ ⟨(-16571/20000), (-1599/100000)⟩ (2147/20000) (94799/100000) (8953/25000) (15491/25000) (2147/20000) (17/250) (3452736452688202619904694207156271453655085137835711244437451/2602031289533774756147876703669759403523200884617520000000000),
      ⟨(217592313/10000000), (169793525149335786913233701/313807265730000000000000000), (984750000/4766016703), (2418445573639663935503562563004224334007/109458192153906177320375000000000000000), (8101654814270939862749814447194169456719/232275535093843046749125000000000000000)⟩⟩,
    slabs := [⟨⟨(-16571/20000), (-1599/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(233/840), (39/140)⟩, ⟨(208638687300923246667/531884000000000000000), (9595314011/20000000000)⟩, (11452227/10000000), (69857/50000), (295361/100000)⟩,
   ⟨(774090068/1494320313), (18406901/12500000), (2734353/100000000)⟩, (217592313/10000000), (139807/100000), (295029/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip233Hull1
#print axioms Sharp.UniformTail.Strip233Hull1.hull_noisy
