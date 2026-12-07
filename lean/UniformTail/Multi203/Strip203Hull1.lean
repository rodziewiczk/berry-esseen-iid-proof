module

public import UniformTail.Multi203.Strip203Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip203Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip203Hull1.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/120), (17/70)⟩ ⟨(-16871/20000), (-879/25000)⟩ (6353/50000) (47209/50000) (41661/100000) (541/800) (6353/50000) (1649/25000) (511929072395612586666629354374215650977476259287845608786989/352804394778280627694944206815061271197165224335525000000000),
      ⟨(18409879/625000), (267248026044468123913233701/300166620460000000000000000), (56312500/295503369), (2016025113018746443971109753228921549698086996203/107192827539534544755089736066200000000000000000), (22306361932758567178846474280129437687955648871483/615669996928871726361880108357000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/120), (17/70)⟩, ⟨(711859244714668009/1952200000000000000), (4730596173/10000000000)⟩, (968941/625000), (150779/100000), (329753/100000)⟩,
   ⟨(3769184337/8645055482), (80317731/50000000), (219319/6250000)⟩, (18409879/625000), (30159/20000), (164177/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip203Hull1
#print axioms Sharp.UniformTail.Strip203Hull1.hull_noisy
