module

public import UniformTail.Multi220.Strip220Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip220Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip220Hull2.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/42), (221/840)⟩ ⟨(-83667/100000), (-42903/100000)⟩ (1691/12500) (9379/10000) (8537/20000) (13741/20000) (1691/12500) (4007/50000) (132971/96000),
      ⟨(33352999/1250000), (1883895291212538196519103309/2773976162580000000000000000), (8549937500/42537826737), (41043121596301017576033976291517836097108297269579/2004795546833662664307645958917000000000000000000), (57455124401653983858776609692259710257415333248331/1662491458392450486682744423743000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-42903/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/42), (221/840)⟩, ⟨(65005976302514588983341/165802660062080000000000), (9204180593/20000000000)⟩, (1755421/1250000), (76769/50000), (319131/100000)⟩,
   ⟨(18118161811/35325482320), (37624157/25000000), (3542343/100000000)⟩, (33352999/1250000), (153627/100000), (63523/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip220Hull2
#print axioms Sharp.UniformTail.Strip220Hull2.hull_noisy
