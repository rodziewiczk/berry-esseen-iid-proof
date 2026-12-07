module

public import UniformTail.Multi280.Strip280Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip280Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip280Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/3), (281/840)⟩ ⟨(-143/200), (5971/100000)⟩ (11971/100000) (93619/100000) (8857/25000) (7189/12500) (11971/100000) (9459/100000) (9876620296783/8400000000000),
      ⟨(164120993/10000000), (552270457500156130519103309/2972489487030000000000000000), (9132500/39894183), (4514936435862727369947622894822641297809/183279211403796963855750000000000000000), (2622836780348948185487287041227677639256849/84125634777316891173591750000000000000000)⟩⟩,
    slabs := [⟨⟨(-143/200), (5971/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/3), (281/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (8637947/10000000), (143721/100000), (259949/100000)⟩,
   ⟨(7048019/12500000), (62871119/50000000), (110091/4000000)⟩, (164120993/10000000), (71857/50000), (259291/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip280Hull1
#print axioms Sharp.UniformTail.Strip280Hull1.hull_noisy
