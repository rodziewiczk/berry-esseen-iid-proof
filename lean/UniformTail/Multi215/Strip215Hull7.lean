module

public import UniformTail.Multi215.Strip215Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull7.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-1373/3125), (-879/25000)⟩ (13543/100000) (46923/50000) (39051/100000) (68731/100000) (13543/100000) (963/12500) (11361/8000),
      ⟨(277219329/10000000), (225625249546415189113233701/305941170850000000000000000), (2400000/12112163), (30459364845338029365005598629906558503030184969423701859/1518417603500147905295577874152452101296875000000000000), (1519134888199764131827096845375739303767923277331901539351/43077241530847176307460438431549247712250000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (14590491/10000000), (14521/10000), (40281/12500)⟩,
   ⟨(4024246593/8645055482), (220062411925/140892078928), (359707/10000000)⟩, (277219329/10000000), (72613/50000), (64257/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull7
#print axioms Sharp.UniformTail.Strip215Hull7.hull_noisy
