module

public import UniformTail.Multi223.Strip223Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip223Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip223Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(223/840), (4/15)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (1197/12500) (95571/100000) (9723/25000) (66343/100000) (1197/12500) (5693/100000) (36298048940205451186802159830326785411018027948327/26547943406902237149569675046085655014465750000000),
      ⟨(27839161/1250000), (256928156361345584745586187/397994974920000000000000000), (176000000/877388913), (35397266269811901838206458877799945649399/1688698272000304276098000000000000000000), (46535740302992931974093000318920765591/1319805606102850174800000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(223/840), (4/15)⟩, ⟨(711859244714668009/1952200000000000000), (2389220807/5000000000)⟩, (1465219/1250000), (146007/100000), (312961/100000)⟩,
   ⟨(154551/312500), (30766489/20000000), (2512343/100000000)⟩, (27839161/1250000), (146109/100000), (15593/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip223Hull0
#print axioms Sharp.UniformTail.Strip223Hull0.hull_noisy
