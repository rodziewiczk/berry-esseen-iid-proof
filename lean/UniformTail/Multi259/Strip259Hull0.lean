module

public import UniformTail.Multi259.Strip259Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip259Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip259Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/120), (13/42)⟩ ⟨(-30821/20000), (-78343/100000)⟩ (9447/100000) (3807/4000) (34981/100000) (1191/2000) (9447/100000) (6827/100000) (86696077441/70000000000),
      ⟨(164284203/10000000), (928215838521989853619103309/2912473175850000000000000000), (2356250000/10774343097), (72293127741346367895133970814177030769423/3010545126126968839426500000000000000000), (89426180234073503618774375553473130319/2690884319945727878700000000000000000)⟩⟩,
    slabs := [⟨⟨(-30821/20000), (-78343/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/120), (13/42)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (8646537/10000000), (140727/100000), (275577/100000)⟩,
   ⟨(27838239/50000000), (17165353/12500000), (568383/25000000)⟩, (164284203/10000000), (28147/20000), (274989/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip259Hull0
#print axioms Sharp.UniformTail.Strip259Hull0.hull_noisy
