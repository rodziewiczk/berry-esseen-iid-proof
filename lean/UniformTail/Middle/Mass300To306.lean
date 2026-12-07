module

public import UniformTail.Middle.Mass300To306Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass300To306
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass300To306.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(5/14), (307/840)⟩ ⟨(-139163/100000), (11041/10000)⟩ (11523/100000) (3747/4000) (36661/100000) (55363/100000) (11523/100000) (501/5000) (779409913503/700000000000),
      ⟨(69315439/5000000), (11646524908848626416794911/159676297830000000000000000), (2556734375/10744023024), (36622373910963804789141472089790401017/1421258136726224821500000000000000000), (68977475100559421118257093861386771052969/2327531327936886928510500000000000000000)⟩⟩,
    slabs := [⟨⟨(-139163/100000), (-28753/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩,
      ⟨⟨(-28753/200000), (11041/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(5/14), (307/840)⟩, ⟨(67521102991018732441/195220000000000000000), (9859070097/20000000000)⟩, (3648181/5000000), (148347/100000), (244027/100000)⟩,
   ⟨(60550687/100000000), (117044431/100000000), (39821/1562500)⟩, (69315439/5000000), (37091/25000), (243563/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 300 306).all
    (fun a => routesRow (massBlock 300 306) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 300 ≤ i.val) (high : i.val ≤ 306)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass300To306
#print axioms Sharp.UniformTail.Mass300To306.all_noisy_rows
