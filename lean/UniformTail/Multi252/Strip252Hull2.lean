module

public import UniformTail.Multi252.Strip252Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip252Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip252Hull2.txt"
private theorem count : cells.length = 13 := by decide +kernel
private def lookup (i : Fin 13) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 13) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 13 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(3/10), (253/840)⟩ ⟨(-40369/50000), (-47/25000)⟩ (2771/20000) (18631/20000) (38799/100000) (15853/25000) (2771/20000) (9479/100000) (1638297791432868984366313413787423057497085777889/1301779149217713803891594755163979363525000000000),
      ⟨(209988589/10000000), (913423056363014240712917/2455636680000000000000000), (9281937500/42623349867), (2479579331843264388364942390788532121/113233486577525538000000000000000000), (4540272736212897931381960331911754021291/141848949845471722854000000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-121201/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩]⟩,
      ⟨⟨(-121201/200000), (-40463/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩]⟩,
      ⟨⟨(-40463/100000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨12, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(3/10), (253/840)⟩, ⟨(69820598821888108729/195220000000000000000), (4827202323/10000000000)⟩, (11052031/10000000), (147361/100000), (14337/5000)⟩,
   ⟨(24838617/50000000), (135066001/100000000), (3348413/100000000)⟩, (209988589/10000000), (147429/100000), (57127/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip252Hull2
#print axioms Sharp.UniformTail.Strip252Hull2.hull_noisy
