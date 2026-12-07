module

public import UniformTail.Multi212.Strip212Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull7.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (2691/20000) (93931/100000) (40531/100000) (69537/100000) (2691/20000) (469/6250) (11361/8000),
      ⟨(140435403/5000000), (235700821653428422813233701/304538585470000000000000000), (46371875/236164369), (23176346432696953588637286283424814998596773997939352350143/1186736716890833660177119425708531563454100000000000000000), (271220465831493321882192017570430090278518091518753564948933/7745362099873644450057939426097352985097625000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (7391337/5000000), (148337/100000), (163277/50000)⟩,
   ⟨(3929524145/8645055482), (218664043717/140892078928), (180319/5000000)⟩, (140435403/5000000), (148423/100000), (162687/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull7
#print axioms Sharp.UniformTail.Strip212Hull7.hull_noisy
