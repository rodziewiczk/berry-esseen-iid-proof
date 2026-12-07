module

public import UniformTail.Multi222.Strip222Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip222Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip222Hull6.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/140), (223/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (12833/100000) (94041/100000) (1177/3125) (16959/25000) (12833/100000) (48/625) (139693/96000),
      ⟨(258129269/10000000), (166067552613223526756282119/252908596710000000000000000), (8599437500/42623742357), (8549109323432567019076102725125844502849/407700905388528333301500000000000000000), (2755931987760907294505813774384769048854069/78655122500937528800215500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/140), (223/840)⟩, ⟨(19521102991018732441/48805000000000000000), (4449664531/10000000000)⟩, (13585751/10000000), (28517/20000), (315671/100000)⟩,
   ⟨(1377682003/2810095519), (108888969513/70653830192), (3347523/100000000)⟩, (258129269/10000000), (14269/10000), (157277/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip222Hull6
#print axioms Sharp.UniformTail.Strip222Hull6.hull_noisy
