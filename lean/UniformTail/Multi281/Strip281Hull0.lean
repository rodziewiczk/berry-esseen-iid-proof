module

public import UniformTail.Multi281.Strip281Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip281Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip281Hull0.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(281/840), (47/140)⟩ ⟨(-14897/10000), (5971/100000)⟩ (12111/100000) (9357/10000) (7229/20000) (28907/50000) (12111/100000) (1197/12500) (821163124249/700000000000),
      ⟨(163792027/10000000), (19881081159041349237744567/110189231180000000000000000), (182125000/793974587), (254925602572530064939769825731536749829/10391780618396951249000000000000000000), (33336267076246263749361893505111747621/1074465265633802163800000000000000000)⟩⟩,
    slabs := [⟨⟨(-14897/10000), (-142999/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-142999/200000), (5971/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(281/840), (47/140)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (8620633/10000000), (29071/20000), (260069/100000)⟩,
   ⟨(56471047/100000000), (31315469/25000000), (1389311/50000000)⟩, (163792027/10000000), (72657/50000), (25941/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip281Hull0
#print axioms Sharp.UniformTail.Strip281Hull0.hull_noisy
