module

public import UniformTail.Multi240.Strip240Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip240Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip240Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(2/7), (241/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13147/100000) (23399/25000) (17941/50000) (32481/50000) (13147/100000) (8601/100000) (42083/32000),
      ⟨(225718689/10000000), (1351987808641744174519103309/2849595366240000000000000000), (9022437500/42657324507), (2500851071391377392402688016353933869469323699/114656051781115401740264424000000000000000000), (141329067905543192895649516886520570150851851551049/4238759258943326187915550685112000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(2/7), (241/840)⟩, ⟨(7570696161468772625729/18177600000000000000000), (182224777/400000000)⟩, (11879931/10000000), (70051/50000), (297313/100000)⟩,
   ⟨(188521/390625), (52384276531/36444955400), (3271373/100000000)⟩, (225718689/10000000), (28029/20000), (18519/6250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip240Hull4
#print axioms Sharp.UniformTail.Strip240Hull4.hull_noisy
