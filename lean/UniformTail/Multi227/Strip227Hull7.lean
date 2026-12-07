module

public import UniformTail.Multi227.Strip227Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip227Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip227Hull7.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(227/840), (19/70)⟩ ⟨(-981/50000), (130309/100000)⟩ (1161/10000) (47303/50000) (7983/20000) (66593/100000) (1161/10000) (6987/100000) (16319302165318582542713864844771669552045797717769/12101606991473554584685945371375253491771250000000),
      ⟨(232172571/10000000), (62507924856120751437744567/103762549450000000000000000), (20187500/99023757), (4149122582923067038204035718384381144967/200718682023168255650375000000000000000), (22966842409255305351778214039642727/668624488382485827500000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (130309/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(227/840), (19/70)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (12219609/10000000), (37073/25000), (309569/100000)⟩,
   ⟨(23986461/50000000), (5976017/4000000), (187321/6250000)⟩, (232172571/10000000), (37063/25000), (308849/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip227Hull7
#print axioms Sharp.UniformTail.Strip227Hull7.hull_noisy
