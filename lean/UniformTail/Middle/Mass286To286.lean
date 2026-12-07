module

public import UniformTail.Middle.Mass286To286Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass286To286
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass286To286.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(143/420), (41/120)⟩ ⟨(-73011/50000), (111553/100000)⟩ (11571/100000) (23443/25000) (3551/10000) (14137/25000) (11571/100000) (2343/25000) (695984180551/600000000000),
      ⟨(1939729/125000), (66097725776988274845586187/426841598340000000000000000), (202437500/876275487), (17402554783364069456899607111990464537117/693093404710099987653000000000000000000), (53475148770401492716642913485927181934697/1725046731874323930711000000000000000000)⟩⟩,
    slabs := [⟨⟨(-73011/50000), (-34469/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-34469/200000), (111553/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(143/420), (41/120)⟩, ⟨(1071859244714668009/3050312500000000000), (4896739317/10000000000)⟩, (102091/125000), (72379/50000), (127627/50000)⟩,
   ⟨(57929203/100000000), (124000807/100000000), (2636057/100000000)⟩, (1939729/125000), (144717/100000), (127309/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 286 286).all
    (fun a => routesRow (massBlock 286 286) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 286 ≤ i.val) (high : i.val ≤ 286)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass286To286
#print axioms Sharp.UniformTail.Mass286To286.all_noisy_rows
