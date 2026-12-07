module

public import UniformTail.Multi244.Strip244Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip244Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip244Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(61/210), (7/24)⟩ ⟨(-40833/50000), (-403/50000)⟩ (399/3125) (46883/50000) (19351/50000) (16017/25000) (399/3125) (43/500) (12961/9600),
      ⟨(108696283/5000000), (179452888098226481445586187/409076704350000000000000000), (2734375/12818376), (66606623171996997322130575996364301894871/2974003040130223560763500000000000000000), (15536692267765647374959439061072691901659/467261338406571560864250000000000000000)⟩⟩,
    slabs := [⟨⟨(-40833/50000), (-403/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(61/210), (7/24)⟩, ⟨(69820598821888108729/195220000000000000000), (9614598189/20000000000)⟩, (5720857/5000000), (36653/25000), (29323/10000)⟩,
   ⟨(103947932519/190902462030), (1125517796/802111185), (98439/3125000)⟩, (108696283/5000000), (73343/50000), (3651/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip244Hull2
#print axioms Sharp.UniformTail.Strip244Hull2.hull_noisy
