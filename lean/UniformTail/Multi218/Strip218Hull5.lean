module

public import UniformTail.Multi218.Strip218Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip218Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip218Hull5.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(109/420), (73/280)⟩ ⟨(-83667/100000), (-107/5000)⟩ (2763/20000) (93699/100000) (7977/20000) (69151/100000) (2763/20000) (399/5000) (11361/8000),
      ⟨(54388963/2000000), (71923252928133985137744567/102439006250000000000000000), (157406250/786979543), (179583366774532885990320117684472412715190735010936731/8952706505902805926367558110206612500000000000000000), (2778809834726108688211729266866990653698874402882371506097/80015957920652396481496929029914140639062500000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(109/420), (73/280)⟩, ⟨(241729493761131127087/593550545796800000000), (4449664531/10000000000)⟩, (2862577/2000000), (5887/4000), (321073/100000)⟩,
   ⟨(4024246593/8645055482), (109365325753/71194632496), (1817579/50000000)⟩, (54388963/2000000), (36803/25000), (12797/4000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip218Hull5
#print axioms Sharp.UniformTail.Strip218Hull5.hull_noisy
