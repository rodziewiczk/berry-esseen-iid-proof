module

public import UniformTail.Multi261.Strip261Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip261Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip261Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(87/280), (131/420)⟩ ⟨(-153491/100000), (-77531/100000)⟩ (9497/100000) (95127/100000) (34873/100000) (14813/25000) (9497/100000) (6931/100000) (161702705569/131250000000),
      ⟨(162258347/10000000), (888229970964910451419103309/2918608401870000000000000000), (9464750000/43096319721), (33732873394534864366183563139279140317923/1396746405605253799667550000000000000000), (223457620334322333298208048907984652940269/6752521678386423873391500000000000000000)⟩⟩,
    slabs := [⟨⟨(-153491/100000), (-77531/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(87/280), (131/420)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (8539913/10000000), (3519/2500), (27399/10000)⟩,
   ⟨(27981477/50000000), (136421187/100000000), (2275919/100000000)⟩, (162258347/10000000), (70357/50000), (273263/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip261Hull0
#print axioms Sharp.UniformTail.Strip261Hull0.hull_noisy
