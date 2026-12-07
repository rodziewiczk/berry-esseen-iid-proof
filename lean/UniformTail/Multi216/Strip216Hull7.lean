module

public import UniformTail.Multi216.Strip216Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip216Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip216Hull7.txt"
private theorem count : cells.length = 17 := by decide +kernel
private def lookup (i : Fin 17) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 17) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 17 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/35), (31/120)⟩ ⟨(-3517/100000), (13663/10000)⟩ (3067/25000) (94487/100000) (5299/12500) (34613/50000) (3067/25000) (3451/50000) (117944052540110511278705486669746298869368459251/84682400427953019680328339036580044487031250000),
      ⟨(64818329/2500000), (25984944055671389622326017/35813307240000000000000000), (86218750/435329397), (1445248144356331532348941128934857232283/73732138163049246582000000000000000000), (10078912237283556215338836526320436766389/289255801265295485802000000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (133113/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩]⟩,
      ⟨⟨(133113/200000), (13663/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/35), (31/120)⟩, ⟨(711859244714668009/1952200000000000000), (9521936877/20000000000)⟩, (3411491/2500000), (152889/100000), (322979/100000)⟩,
   ⟨(45462011/100000000), (4820269/3125000), (1630067/50000000)⟩, (64818329/2500000), (30607/20000), (161103/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip216Hull7
#print axioms Sharp.UniformTail.Strip216Hull7.hull_noisy
