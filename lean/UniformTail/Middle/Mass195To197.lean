module

public import UniformTail.Middle.Mass195To197Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass195To197
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass195To197.txt"
private theorem count : cells.length = 26 := by decide +kernel
private def lookup (i : Fin 26) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 26) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 26 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(13/56), (33/140)⟩ ⟨(-20649/12500), (878/625)⟩ (10909/100000) (23819/25000) (40419/100000) (8413/12500) (10909/100000) (5447/100000) (3967414002230890891636753455165650896278132088670316190398447/2673077769534341359295245668062910621038038598853550000000000),
      ⟨(18409879/625000), (289379902363494591313233701/297111090360000000000000000), (882750000/4748667371), (7637365055812403883700701908751173202965824568153/409271184838750857815804225166000000000000000000), (2452852001640629852873329307196805365939480196961/65632057515479332304525727398000000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-44387/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨19, by decide⟩, .leaf ⟨22, by decide⟩, .leaf ⟨24, by decide⟩]⟩,
      ⟨⟨(-44387/50000), (-3089/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨20, by decide⟩, .leaf ⟨22, by decide⟩, .leaf ⟨24, by decide⟩]⟩,
      ⟨⟨(-3089/25000), (878/625)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨18, by decide⟩, .leaf ⟨21, by decide⟩, .leaf ⟨23, by decide⟩, .leaf ⟨25, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(13/56), (33/140)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (968941/625000), (147509/100000), (166683/50000)⟩,
   ⟨(3769184337/8645055482), (83126021/50000000), (3088421/100000000)⟩, (18409879/625000), (147587/100000), (166683/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 195 197).all
    (fun a => routesRow (massBlock 195 197) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 195 ≤ i.val) (high : i.val ≤ 197)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass195To197
#print axioms Sharp.UniformTail.Mass195To197.all_noisy_rows
