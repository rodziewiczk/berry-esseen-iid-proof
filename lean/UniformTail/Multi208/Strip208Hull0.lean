module

public import UniformTail.Multi208.Strip208Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip208Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip208Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(26/105), (209/840)⟩ ⟨(-82447/50000), (-42177/50000)⟩ (79/1000) (24119/25000) (39607/100000) (67961/100000) (79/1000) (4321/100000) (94168066700081627128561338602328779488265211820966851/65556387733175119651245871426304515008116600000000000),
      ⟨(60026491/2500000), (2245295398995014609719103309/2723636126610000000000000000), (2060609375/10785083211), (6070038862908042727328443502105354749543/300657001719293225653500000000000000000), (2743230264040677581109811934463156603421153/74319152785386739800165750000000000000000)⟩⟩,
    slabs := [⟨⟨(-82447/50000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(26/105), (209/840)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (3159289/2500000), (147287/100000), (164263/50000)⟩,
   ⟨(48667319/100000000), (163782221/100000000), (544029/25000000)⟩, (60026491/2500000), (147261/100000), (163667/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip208Hull0
#print axioms Sharp.UniformTail.Strip208Hull0.hull_noisy
