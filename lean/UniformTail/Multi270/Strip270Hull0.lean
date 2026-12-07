module

public import UniformTail.Multi270.Strip270Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip270Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip270Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/28), (271/840)⟩ ⟨(-37299/25000), (-75377/100000)⟩ (2297/25000) (95173/100000) (17061/50000) (57439/100000) (2297/25000) (7003/100000) (2023022176727/1680000000000),
      ⟨(149186119/10000000), (719187593535553141519103309/2945113538220000000000000000), (1927487500/8629065963), (6728779209543672964895034863236228950013/269252072686890373252200000000000000000), (1329544642954201179715944981271134322506023/40552086627819972615081000000000000000000)⟩⟩,
    slabs := [⟨⟨(-37299/25000), (-75377/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/28), (271/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (7851901/10000000), (35063/25000), (132633/50000)⟩,
   ⟨(57854103/100000000), (133102469/100000000), (432957/20000000)⟩, (149186119/10000000), (28041/20000), (33107/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip270Hull0
#print axioms Sharp.UniformTail.Strip270Hull0.hull_noisy
