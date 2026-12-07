module

public import UniformTail.Multi214.Strip214Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-20649/12500), (-42177/50000)⟩ (541/6250) (96083/100000) (9833/25000) (67361/100000) (541/6250) (4897/100000) (8831732478845916040182713037027571275595288126360219/6275140184893519283244387788835225463904040000000000),
      ⟨(29165171/1250000), (2060633880893776403119103309/2749289681250000000000000000), (2099609375/10767428658), (3735203485129013777183889417781016633051/182372075622548384146875000000000000000), (1566443711193290268559308665758529777551/43262359452473761490625000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(711859244714668009/1952200000000000000), (9521936877/20000000000)⟩, (1535009/1250000), (18349/12500), (161097/50000)⟩,
   ⟨(48899191/100000000), (159613189/100000000), (292031/12500000)⟩, (29165171/1250000), (146761/100000), (321039/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull0
#print axioms Sharp.UniformTail.Strip214Hull0.hull_noisy
