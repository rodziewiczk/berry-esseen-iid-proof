module

public import UniformTail.Middle.Mass191To194Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass191To194
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass191To194.txt"
private theorem count : cells.length = 11 := by decide +kernel
private def lookup (i : Fin 11) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 11) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 11 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(191/840), (13/56)⟩ ⟨(-2059/1250), (34663/25000)⟩ (4949/50000) (95723/100000) (39257/100000) (16501/25000) (4949/50000) (152/3125) (30082226745307560775715574414168606011319244106312661277949/20025212667552431171675086096804882540512960011627500000000),
      ⟨(18409879/625000), (300775962540507825013233701/295539760460000000000000000), (16796875/91555079), (102450247324462069544619573988433834982393/5462161271497346241287000000000000000000), (4346391514249456797518530567334479260249/113853802648674449683000000000000000000)⟩⟩,
    slabs := [⟨⟨(-2059/1250), (-6517/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩]⟩,
      ⟨⟨(-6517/50000), (34663/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(191/840), (13/56)⟩, ⟨(72694968610474829089/195220000000000000000), (9421889037/20000000000)⟩, (968941/625000), (72301/50000), (166683/50000)⟩,
   ⟨(3752582251/8443993156), (42303491/25000000), (709877/25000000)⟩, (18409879/625000), (72369/50000), (166683/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 191 194).all
    (fun a => routesRow (massBlock 191 194) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 191 ≤ i.val) (high : i.val ≤ 194)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass191To194
#print axioms Sharp.UniformTail.Mass191To194.all_noisy_rows
