module

public import UniformTail.Multi252.Strip252Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip252Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip252Hull1.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(3/10), (253/840)⟩ ⟨(-40369/50000), (-47/25000)⟩ (2659/20000) (93387/100000) (7687/20000) (63157/100000) (2659/20000) (1859/20000) (7777616116490790197454303023551236850864841254853715770419/6171713504471182659289154489993240290042137981525000000000),
      ⟨(2616927/125000), (913423056363014240712917/2455636680000000000000000), (9281937500/42681081177), (17633468081598706812913523327354795231149335481/777314495219940747030703098000000000000000000), (7059729133065781530756699314362980223245797704513/217559086838324485797478611522000000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(3/10), (253/840)⟩, ⟨(83402281756707328692867/228886400000000000000000), (9666763839/20000000000)⟩, (137733/125000), (73341/50000), (286383/100000)⟩,
   ⟨(5024746427/9233321558), (4239179/3125000), (3217503/100000000)⟩, (2616927/125000), (146749/100000), (1783/625)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip252Hull1
#print axioms Sharp.UniformTail.Strip252Hull1.hull_noisy
