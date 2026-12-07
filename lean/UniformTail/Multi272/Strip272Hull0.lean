module

public import UniformTail.Multi272.Strip272Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip272Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip272Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(34/105), (13/40)⟩ ⟨(-37151/25000), (-9289/12500)⟩ (289/3125) (1189/1250) (2133/6250) (11417/20000) (289/3125) (1779/25000) (239658470183/200000000000),
      ⟨(147642749/10000000), (10857833580451964116176243/46837484990000000000000000), (21937500/97829633), (2145439233702640257105792246996720263147/85399519596162964580750000000000000000), (6024557998746917735987247823906129811427/184531147044100222765750000000000000000)⟩⟩,
    slabs := [⟨⟨(-37151/25000), (-9289/12500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(34/105), (13/40)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (7770671/10000000), (140351/100000), (32971/12500)⟩,
   ⟨(29065473/50000000), (33057049/25000000), (2170367/100000000)⟩, (147642749/10000000), (140449/100000), (263091/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip272Hull0
#print axioms Sharp.UniformTail.Strip272Hull0.hull_noisy
