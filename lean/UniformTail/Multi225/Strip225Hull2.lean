module

public import UniformTail.Multi225.Strip225Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip225Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip225Hull2.txt"
private theorem count : cells.length = 12 := by decide +kernel
private def lookup (i : Fin 12) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 12) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 12 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(15/56), (113/420)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6797/50000) (93699/100000) (20879/50000) (67531/100000) (6797/50000) (8177/100000) (334322232704187984281062487542602621445243017149095779509227/246685772789840460468070742085145800715118696742487500000000),
      ⟨(255659079/10000000), (1742665370132339691019103309/2793828019500000000000000000), (8672750000/42551985483), (2192762424798581870827295485201296006356610637711/106635005538089700966148754109000000000000000000), (103408491302483629943028875035607393340171154769/3024919776915150355545633777000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-126079/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩]⟩,
      ⟨⟨(-126079/200000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(15/56), (113/420)⟩, ⟨(711859244714668009/1952200000000000000), (4767213923/10000000000)⟩, (13455741/10000000), (75957/50000), (19491/6250)⟩,
   ⟨(2262301796/4528877805), (36983303/25000000), (3510237/100000000)⟩, (255659079/10000000), (6073/4000), (77873/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip225Hull2
#print axioms Sharp.UniformTail.Strip225Hull2.hull_noisy
