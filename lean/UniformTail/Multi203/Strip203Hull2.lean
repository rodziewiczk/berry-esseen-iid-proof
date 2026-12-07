module

public import UniformTail.Multi203.Strip203Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip203Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip203Hull2.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/120), (17/70)⟩ ⟨(-3517/100000), (137523/100000)⟩ (10933/100000) (23801/25000) (41257/100000) (6831/10000) (10933/100000) (5701/100000) (2986665335029460072784145281397331228431559965053289/2053301475438243989628345188463228151297025000000000),
      ⟨(279100253/10000000), (267248026044468123913233701/300166620460000000000000000), (901000000/4751323759), (11733151288218537083590543934075589435983/615275105402873308211000000000000000000), (6137749467274272038954745445422906900981/167834037533619496459000000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (67003/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩,
      ⟨⟨(67003/100000), (102263/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩,
      ⟨⟨(102263/100000), (137523/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/120), (17/70)⟩, ⟨(711859244714668009/1952200000000000000), (4730596173/10000000000)⟩, (14689487/10000000), (75097/50000), (331743/100000)⟩,
   ⟨(22279253/50000000), (162838907/100000000), (3034209/100000000)⟩, (279100253/10000000), (75119/50000), (165367/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip203Hull2
#print axioms Sharp.UniformTail.Strip203Hull2.hull_noisy
