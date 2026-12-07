module

public import UniformTail.Multi206.Strip206Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip206Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip206Hull4.txt"
private theorem count : cells.length = 13 := by decide +kernel
private def lookup (i : Fin 13) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 13) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 13 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(103/420), (69/280)⟩ ⟨(-3517/100000), (69267/50000)⟩ (463/4000) (23727/25000) (21099/50000) (3461/5000) (463/4000) (6137/100000) (12339321365384550751942499280193857524631142613687/8575260424904484071243726983769915638556250000000),
      ⟨(276710091/10000000), (256512209902454890213233701/301651703150000000000000000), (454968750/2372180699), (1372041667984717451398996317403186502169/71913216846885762141500000000000000000), (19832397988710829049271472700867318567601/551088166884529631654500000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (135017/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(135017/200000), (82417/80000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(82417/80000), (69267/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(103/420), (69/280)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (14563689/10000000), (152351/100000), (82733/25000)⟩,
   ⟨(5555457/12500000), (80212659/50000000), (1588149/50000000)⟩, (276710091/10000000), (152351/100000), (20633/6250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip206Hull4
#print axioms Sharp.UniformTail.Strip206Hull4.hull_noisy
