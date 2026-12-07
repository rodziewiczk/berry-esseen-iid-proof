module

public import UniformTail.Multi238.Strip238Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip238Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip238Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/60), (239/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (12543/100000) (46987/50000) (1219/3125) (64569/100000) (12543/100000) (8093/100000) (897870046628290397692409452695021361845067047580387234578281/686893002243044935767313975712656998947948346711300000000000),
      ⟨(11150511/500000), (1401217092688823576719103309/2842480211130000000000000000), (8977437500/42714861777), (254404815645572198432338509523206295906647535819/11737389931149720726303212154700000000000000000), (182099560807399128759892136039661691100915665599179/5420500126069176969040615861520250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/60), (239/840)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9521936877/20000000000)⟩, (586869/500000), (7347/5000), (297413/100000)⟩,
   ⟨(314088499/609651129), (28581407/20000000), (3140903/100000000)⟩, (11150511/500000), (146889/100000), (74227/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip238Hull3
#print axioms Sharp.UniformTail.Strip238Hull3.hull_noisy
