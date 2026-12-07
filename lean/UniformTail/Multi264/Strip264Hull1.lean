module

public import UniformTail.Multi264.Strip264Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip264Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip264Hull1.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/35), (53/168)⟩ ⟨(-77303/100000), (1051/50000)⟩ (13631/100000) (46527/50000) (37699/100000) (7663/12500) (13631/100000) (62/625) (684595073521/560000000000),
      ⟨(96697023/5000000), (829901779716791348119103309/2927643037200000000000000000), (2380859375/10670510529), (295993362923365087983877113498555746221/12959206156226636964000000000000000000), (8494441476363764941735591910510124584423/270630006756009325336800000000000000000)⟩⟩,
    slabs := [⟨⟨(-77303/100000), (1051/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/35), (53/168)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (5089317/5000000), (3657/2500), (137863/50000)⟩,
   ⟨(25942051/50000000), (65098191/50000000), (803831/25000000)⟩, (96697023/5000000), (18293/12500), (34337/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip264Hull1
#print axioms Sharp.UniformTail.Strip264Hull1.hull_noisy
