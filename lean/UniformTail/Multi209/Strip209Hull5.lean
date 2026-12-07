module

public import UniformTail.Multi209.Strip209Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip209Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip209Hull5.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(209/840), (1/4)⟩ ⟨(-16871/20000), (-8787/20000)⟩ (82/625) (94127/100000) (40731/100000) (69163/100000) (82/625) (7157/100000) (20111059791650666437326901319639498004113955859952430696117/14137688301640328213336045413220093281072815154705000000000),
      ⟨(35538113/1250000), (11714117862163888405392081/14433756730000000000000000), (4687500/24112027), (2827537660328065642667209082644018656214563030941/146665288526265922960272122341100000000000000000), (175857905096046443593996148821222346297605882287/4975898183016111079312408227625000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-297/400)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩,
      ⟨⟨(-297/400), (-12829/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(209/840), (1/4)⟩, ⟨(241729493761131127087/598674639737600000000), (441568529/1000000000)⟩, (1870427/1250000), (148807/100000), (164077/50000)⟩,
   ⟨(3902693041/8724690215), (156760627/100000000), (887973/25000000)⟩, (35538113/1250000), (18601/12500), (81741/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip209Hull5
#print axioms Sharp.UniformTail.Strip209Hull5.hull_noisy
