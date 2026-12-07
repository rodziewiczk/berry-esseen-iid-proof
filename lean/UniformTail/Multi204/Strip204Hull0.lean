module

public import UniformTail.Multi204.Strip204Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip204Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip204Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/70), (41/168)⟩ ⟨(-41077/25000), (-42177/50000)⟩ (7347/100000) (48377/50000) (39817/100000) (68293/100000) (7347/100000) (1963/50000) (2187075950994456569044613501915238685873008982163417/1501210204812734974592197740967347994467168000000000),
      ⟨(9784753/400000), (2372804704629173414119103309/2705982954570000000000000000), (8135937500/43194719169), (15637606300132655985335393135076541609033/781811873289387049701375000000000000000), (8698903852639893671466714325499801090117/232412678672756750563500000000000000000)⟩⟩,
    slabs := [⟨⟨(-41077/25000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/70), (41/168)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (514987/400000), (147633/100000), (332553/100000)⟩,
   ⟨(9711927/20000000), (166691819/100000000), (2052791/100000000)⟩, (9784753/400000), (73851/50000), (16577/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip204Hull0
#print axioms Sharp.UniformTail.Strip204Hull0.hull_noisy
