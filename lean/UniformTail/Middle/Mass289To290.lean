module

public import UniformTail.Middle.Mass289To290Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass289To290
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass289To290.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(289/840), (97/280)⟩ ⟨(-144809/100000), (111189/100000)⟩ (11559/100000) (93749/100000) (17841/50000) (56207/100000) (11559/100000) (4753/50000) (3219775807313/2800000000000),
      ⟨(151449931/10000000), (45262383996084346613233701/333082197070000000000000000), (554718750/2385892271), (285625181078048551698359275763117854412191/11303104233040083390545500000000000000000), (72794443364808942276263118424307260997379/2368963634238810740477937500000000000000)⟩⟩,
    slabs := [⟨⟨(-144809/100000), (-161619/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-161619/200000), (-1681/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩]⟩,
      ⟨⟨(-1681/10000), (111189/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(289/840), (97/280)⟩, ⟨(1071859244714668009/3050312500000000000), (4896739317/10000000000)⟩, (7971049/10000000), (72687/50000), (12643/5000)⟩,
   ⟨(29242171/50000000), (122560253/100000000), (1308321/50000000)⟩, (151449931/10000000), (145353/100000), (252111/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 289 290).all
    (fun a => routesRow (massBlock 289 290) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 289 ≤ i.val) (high : i.val ≤ 290)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass289To290
#print axioms Sharp.UniformTail.Mass289To290.all_noisy_rows
