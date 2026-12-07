module

public import UniformTail.Multi209.Strip209Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip209Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip209Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(209/840), (1/4)⟩ ⟨(-8251/5000), (-42177/50000)⟩ (8023/100000) (96413/100000) (39609/100000) (2119/3125) (8023/100000) (4409/100000) (1190821087810714863672276319366788216195139829264619/831875054851500424495920844158960196318360000000000),
      ⟨(238894049/10000000), (11714117862163888405392081/14433756730000000000000000), (9375000/48898853), (10398443540310934888534257047149018631633/513739864782721717908500000000000000000), (206849015310332897872737461763563546517/5616491558108032971500000000000000000)⟩⟩,
    slabs := [⟨⟨(-8251/5000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(209/840), (1/4)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (12573371/10000000), (73583/50000), (40867/12500)⟩,
   ⟨(9741943/20000000), (40770613/25000000), (1101147/50000000)⟩, (238894049/10000000), (36821/25000), (81537/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip209Hull0
#print axioms Sharp.UniformTail.Strip209Hull0.hull_noisy
