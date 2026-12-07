module

public import UniformTail.Multi248.Strip248Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip248Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip248Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/105), (83/280)⟩ ⟨(-159571/100000), (-80737/100000)⟩ (983/10000) (23783/25000) (1811/5000) (12373/20000) (983/10000) (419/6250) (541052495795297913427248488635817543978559311226401/424732380286941638887472607983587566496600000000000),
      ⟨(91237601/5000000), (129319325139269618413233701/319677571990000000000000000), (1021937500/4781393197), (53100812524468871451467498804463469673073/2312304602914835696534500000000000000000), (41710191404338476908543904500290975631/1238655470950157789889062500000000000)⟩⟩,
    slabs := [⟨⟨(-159571/100000), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/105), (83/280)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (4801979/5000000), (142133/100000), (286633/100000)⟩,
   ⟨(26697027/50000000), (141643737/100000000), (2420547/100000000)⟩, (91237601/5000000), (71103/50000), (143001/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip248Hull0
#print axioms Sharp.UniformTail.Strip248Hull0.hull_noisy
