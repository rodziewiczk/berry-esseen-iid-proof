module

public import UniformTail.Middle.Mass354To407Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass354To407
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass354To407.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(59/140), (17/35)⟩ ⟨(-55721/50000), (101911/100000)⟩ (7233/100000) (96333/100000) (10377/25000) (24823/50000) (6327/100000) (7233/100000) (35042877563/35000000000),
      ⟨(73436007/10000000), (12924215149313659519/79512980400000000000000), (612000000/2413224079), (735097557642499245648414797813511087674234593/24981939051266329242615529500000000000000000), (2429978416226722607273014892868172217761033949/94411942958678258964936831750000000000000000)⟩⟩,
    slabs := [⟨⟨(-55721/50000), (101911/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(59/140), (17/35)⟩, ⟨(19652990147288296201947/49155200000000000000000), (4999100493/10000000000)⟩, (3865053/10000000), (33231/20000), (50177/25000)⟩,
   ⟨(38667027/50000000), (80759208823/79985607888), (750529/50000000)⟩, (73436007/10000000), (41527/25000), (50177/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 354 407).all
    (fun a => routesRow (massBlock 354 407) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 354 ≤ i.val) (high : i.val ≤ 407)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass354To407
#print axioms Sharp.UniformTail.Mass354To407.all_noisy_rows
