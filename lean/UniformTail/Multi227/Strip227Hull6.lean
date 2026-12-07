module

public import UniformTail.Multi227.Strip227Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip227Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip227Hull6.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(227/840), (19/70)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (13697/100000) (93577/100000) (19277/50000) (16893/25000) (13697/100000) (4189/50000) (11361/8000),
      ⟨(126927543/5000000), (62507924856120751437744567/103762549450000000000000000), (969000000/4727660581), (1141066671999494525593528520042643582522855750185873/54701722330978496795997556409549437500000000000000), (57539285876431943602964403507035992206249904091/1687119716645043136725786067740000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(227/840), (19/70)⟩, ⟨(19521102991018732441/48805000000000000000), (9001370351/20000000000)⟩, (6680397/5000000), (144699/100000), (9733/3125)⟩,
   ⟨(922663844/1905842745), (53615728803/36005481404), (3517131/100000000)⟩, (126927543/5000000), (9053/6250), (155091/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip227Hull6
#print axioms Sharp.UniformTail.Strip227Hull6.hull_noisy
