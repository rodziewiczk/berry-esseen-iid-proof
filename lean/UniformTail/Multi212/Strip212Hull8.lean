module

public import UniformTail.Multi212.Strip212Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull8.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-1373/3125), (-879/25000)⟩ (6847/50000) (46909/50000) (20159/50000) (69239/100000) (6847/50000) (763/10000) (11361/8000),
      ⟨(141628641/5000000), (235700821653428422813233701/304538585470000000000000000), (46371875/236013204), (288533410295660029362034950662104367021660867300777944684799/14763730189599978233052642822471721979608062500000000000000), (43745605552731184696381778862938347952323596584490583591959/1247098675569609637511325070463232780861500000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (7454139/5000000), (29577/20000), (325379/100000)⟩,
   ⟨(3929524145/8645055482), (218664043717/140892078928), (45851/1250000)⟩, (141628641/5000000), (29579/20000), (324597/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull8
#print axioms Sharp.UniformTail.Strip212Hull8.hull_noisy
