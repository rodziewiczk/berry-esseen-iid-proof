module

public import UniformTail.Multi201.Strip201Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip201Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip201Hull1.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(67/280), (101/420)⟩ ⟨(-3517/100000), (68417/50000)⟩ (10491/100000) (23851/25000) (20291/50000) (67689/100000) (10491/100000) (1083/20000) (2598018321686173378980662060792929646072904003358297/1773036592861837449756537044564509148642475000000000),
      ⟨(280687741/10000000), (2470747537977292517419103309/2692447771230000000000000000), (1610950000/8561190771), (23640487904824499330087160594193455315233/1239523004285298966859500000000000000000), (1318645795545020782160979369840987222922469/35682818116259327828020500000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (68417/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(67/280), (101/420)⟩, ⟨(711859244714668009/1952200000000000000), (4730596173/10000000000)⟩, (14773039/10000000), (148627/100000), (332553/100000)⟩,
   ⟨(44645279/100000000), (8224081/5000000), (586869/20000000)⟩, (280687741/10000000), (29743/20000), (66227/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip201Hull1
#print axioms Sharp.UniformTail.Strip201Hull1.hull_noisy
