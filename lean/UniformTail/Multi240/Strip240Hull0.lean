module

public import UniformTail.Multi240.Strip240Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip240Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip240Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(2/7), (241/840)⟩ ⟨(-16351/10000), (-20601/25000)⟩ (101/1000) (11889/12500) (37239/100000) (63591/100000) (101/1000) (6597/100000) (232030763335522473960572813485211397477472685759/178304678461161893129127072135103479778125000000),
      ⟨(19698611/1000000), (1351987808641744174519103309/2849595366240000000000000000), (9022437500/42983186463), (342364272122254438574011222651404147931/15418669531944385627200000000000000000), (906690772055626958659612870850362227236611/26667762295287430866024000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16351/10000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(2/7), (241/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (1036769/1000000), (71801/50000), (295439/100000)⟩,
   ⟨(12939409/25000000), (144962953/100000000), (2532457/100000000)⟩, (19698611/1000000), (71821/50000), (294441/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip240Hull0
#print axioms Sharp.UniformTail.Strip240Hull0.hull_noisy
