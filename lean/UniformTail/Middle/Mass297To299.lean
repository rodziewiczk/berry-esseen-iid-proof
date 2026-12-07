module

public import UniformTail.Middle.Mass297To299Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass297To299
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass297To299.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(99/280), (5/14)⟩ ⟨(-141117/100000), (21611/20000)⟩ (2733/25000) (93983/100000) (3529/10000) (341/625) (2733/25000) (933/10000) (5643409657/5000000000),
      ⟨(69759963/5000000), (2987477874549513228475791/30491836060000000000000000), (56250000/239010779), (297780624761367299654080660249197930469/11439628641892933564600000000000000000), (131558227594380894037241145130750344897/4313525372996010241000000000000000000)⟩⟩,
    slabs := [⟨⟨(-141117/100000), (21611/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(99/280), (5/14)⟩, ⟨(67521102991018732441/195220000000000000000), (2456470581/5000000000)⟩, (3671577/5000000), (72797/50000), (122843/50000)⟩,
   ⟨(60617927/100000000), (120084711/100000000), (122229/5000000)⟩, (69759963/5000000), (72813/50000), (244979/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 297 299).all
    (fun a => routesRow (massBlock 297 299) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 297 ≤ i.val) (high : i.val ≤ 299)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass297To299
#print axioms Sharp.UniformTail.Mass297To299.all_noisy_rows
