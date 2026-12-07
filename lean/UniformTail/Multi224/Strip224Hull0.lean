module

public import UniformTail.Multi224.Strip224Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip224Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip224Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(4/15), (15/56)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (9433/100000) (95621/100000) (3853/10000) (33019/50000) (9433/100000) (1411/25000) (38285761703919444501660858508339479738118279/28082741454166140411343433870721083075000000),
      ⟨(219537077/10000000), (196719021295375488013233701/309989919260000000000000000), (240234375/1194753721), (572055990280141663278197767167224208263/27117724377665766537000000000000000000), (674872008842145516276157917761733382499/19139144813671259433000000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(4/15), (15/56)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (11554583/10000000), (72721/50000), (311453/100000)⟩,
   ⟨(49774223/100000000), (153495221/100000000), (617271/25000000)⟩, (219537077/10000000), (72697/50000), (310543/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip224Hull0
#print axioms Sharp.UniformTail.Strip224Hull0.hull_noisy
