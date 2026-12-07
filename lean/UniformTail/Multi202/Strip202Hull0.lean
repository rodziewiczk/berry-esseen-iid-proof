module

public import UniformTail.Multi202.Strip202Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip202Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip202Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(101/420), (29/120)⟩ ⟨(-32713/20000), (-42177/50000)⟩ (3373/50000) (97019/100000) (9751/25000) (1691/2500) (3373/50000) (357/10000) (10182444063969851592427745604677934815921730141781/6936124136924373724248120009239104969633500000000),
      ⟨(7631521/312500), (348268549359464688045586187/385283986200000000000000000), (164937500/882895509), (3523110768093333853867874880116836042141/175563331679407421442000000000000000000), (22191041292637798118344073095321547448209/585113683835280018426000000000000000000)⟩⟩,
    slabs := [⟨⟨(-32713/20000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(101/420), (29/120)⟩, ⟨(711859244714668009/1952200000000000000), (4730596173/10000000000)⟩, (401659/312500), (145723/100000), (332553/100000)⟩,
   ⟨(24411411/50000000), (168542273/100000000), (1900499/100000000)⟩, (7631521/312500), (145877/100000), (66389/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip202Hull0
#print axioms Sharp.UniformTail.Strip202Hull0.hull_noisy
