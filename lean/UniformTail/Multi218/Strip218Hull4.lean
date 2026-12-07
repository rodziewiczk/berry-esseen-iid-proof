module

public import UniformTail.Multi218.Strip218Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip218Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip218Hull4.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(109/420), (73/280)⟩ ⟨(-83667/100000), (-107/5000)⟩ (11893/100000) (23603/25000) (17859/50000) (32643/50000) (11893/100000) (1743/25000) (2592455946793210001099946353146711792857622280429447860103539/1871563744244466027475339150005367564119345729586560000000000),
      ⟨(401584/15625), (71923252928133985137744567/102439006250000000000000000), (944437500/4745879663), (2924318350381978167930217421883386818936477702479/141376456327088946077452357813281250000000000000), (5770486393904229272917468997297094460359534341021/163546860523244825933441207362500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(109/420), (73/280)⟩, ⟨(1239025825575897012889/2908416000000000000000), (4444136143/10000000000)⟩, (21136/15625), (69073/50000), (156679/50000)⟩,
   ⟨(4193571851/8888272286), (153179253/100000000), (3145313/100000000)⟩, (401584/15625), (34561/25000), (312071/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip218Hull4
#print axioms Sharp.UniformTail.Strip218Hull4.hull_noisy
