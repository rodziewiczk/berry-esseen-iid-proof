module

public import UniformTail.Multi198.Strip198Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip198Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip198Hull0.txt"
private theorem count : cells.length = 14 := by decide +kernel
private def lookup (i : Fin 14) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 14) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 14 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(33/140), (199/840)⟩ ⟨(-20649/12500), (-879/25000)⟩ (1117/10000) (19027/20000) (1267/3125) (67719/100000) (1117/10000) (5633/100000) (67062445371360245806975777953907694204468011115675254210985341/45349812786172955948857356116356560799522635207710337500000000),
      ⟨(18409879/625000), (2570671103430411620719103309/2678655213360000000000000000), (7972437500/42711137973), (518283574699119496558369784186932123423115830945261/27636367555955189483386511016972000000000000000000), (65257650857865778514778591749538944120370090318917/1754862712914340904077219012908000000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(-42177/50000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(33/140), (199/840)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (968941/625000), (148343/100000), (166683/50000)⟩,
   ⟨(3769184337/8645055482), (10334201/6250000), (3149347/100000000)⟩, (18409879/625000), (148401/100000), (166683/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip198Hull0
#print axioms Sharp.UniformTail.Strip198Hull0.hull_noisy
