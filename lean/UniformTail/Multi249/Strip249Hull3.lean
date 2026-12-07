module

public import UniformTail.Multi249.Strip249Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip249Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip249Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(83/280), (25/84)⟩ ⟨(-189/100000), (3746/3125)⟩ (10597/100000) (18949/20000) (1821/5000) (1237/2000) (10597/100000) (3621/50000) (1201059267771077465610457427739096302294464798123/945619227659778975620029583208327455376000000000),
      ⟨(4696971/250000), (103759096091580624056282119/261857241450000000000000000), (576171875/2684623662), (334906809796171720532093810719615973779/14686609924886940676125000000000000000), (1564630784331705285119086021231449559/46887220030541114700000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (3746/3125)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(83/280), (25/84)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (247209/250000), (71319/50000), (142953/50000)⟩,
   ⟨(3293991/6250000), (28051467/20000000), (81209/3125000)⟩, (4696971/250000), (713/500), (285121/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip249Hull3
#print axioms Sharp.UniformTail.Strip249Hull3.hull_noisy
