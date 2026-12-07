module

public import UniformTail.Multi213.Strip213Hull9Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull9
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull9.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-1373/3125), (-879/25000)⟩ (6839/50000) (93821/100000) (40083/100000) (69219/100000) (6839/50000) (7687/100000) (11361/8000),
      ⟨(282249503/10000000), (2090860597214816104219103309/2745081966060000000000000000), (2093187500/10622233377), (16213458111902747392482541502562125927789211622999036804487/818281431566816586624130513737383685303000000000000000000), (13854573295726143518521822787915273631826395774010152422462059/392917757112202773098988468805654594193619000000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (14855237/10000000), (147267/100000), (324587/100000)⟩,
   ⟨(4053427872/8724690215), (220062411925/140892078928), (913303/25000000)⟩, (282249503/10000000), (29483/20000), (10119/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull9
#print axioms Sharp.UniformTail.Strip213Hull9.hull_noisy
