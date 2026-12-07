module

public import UniformTail.Multi230.Strip230Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip230Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip230Hull5.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(23/84), (11/40)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (13961/100000) (93459/100000) (41427/100000) (8407/12500) (13961/100000) (8617/100000) (11361/8000),
      ⟨(24850651/1000000), (25506944169478431516176243/44651427750000000000000000), (9968750/48222831), (86347870202326368000942368850439121683/4166099318080166307750000000000000000), (45270696921729409798614002518009306897/1348092079822426900500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(23/84), (11/40)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (1307929/1000000), (37837/25000), (154227/50000)⟩,
   ⟨(46492720852/93767998275), (29010397/20000000), (1777169/50000000)⟩, (24850651/1000000), (18917/12500), (15369/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip230Hull5
#print axioms Sharp.UniformTail.Strip230Hull5.hull_noisy
