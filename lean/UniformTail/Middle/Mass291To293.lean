module

public import UniformTail.Middle.Mass291To293Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass291To293
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass291To293.txt"
private theorem count : cells.length = 11 := by decide +kernel
private def lookup (i : Fin 11) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 11) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 11 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(97/280), (7/20)⟩ ⟨(-17821/12500), (55601/50000)⟩ (11619/100000) (46851/50000) (17979/50000) (561/1000) (11619/100000) (193/2000) (142828809/125000000),
      ⟨(4664329/312500), (75897823486217278132159/619441040000000000000000), (5687500/24345637), (14199263158200020559697676349509738803/560533337493149050400000000000000000), (38575707701452363821462179793083385693/1264861483025264908000000000000000000)⟩⟩,
    slabs := [⟨⟨(-17821/12500), (-158251/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩,
      ⟨⟨(-158251/200000), (-15683/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩]⟩,
      ⟨⟨(-15683/100000), (55601/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨10, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(97/280), (7/20)⟩, ⟨(1071859244714668009/3050312500000000000), (9825719787/20000000000)⟩, (245491/312500), (73009/50000), (62791/25000)⟩,
   ⟨(11757271/20000000), (121422347/100000000), (654363/25000000)⟩, (4664329/312500), (146069/100000), (62637/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 291 293).all
    (fun a => routesRow (massBlock 291 293) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 291 ≤ i.val) (high : i.val ≤ 293)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass291To293
#print axioms Sharp.UniformTail.Mass291To293.all_noisy_rows
