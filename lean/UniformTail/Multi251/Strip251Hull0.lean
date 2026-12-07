module

public import UniformTail.Multi251.Strip251Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip251Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip251Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(251/840), (3/10)⟩ ⟨(-157361/100000), (-80737/100000)⟩ (9483/100000) (95257/100000) (17801/50000) (15261/25000) (9483/100000) (6581/100000) (806363415367354757391876027212608875278107220199/637875621381241888341345363561685848800000000000),
      ⟨(87585459/5000000), (17412104167465197816176243/45825756950000000000000000), (1750000/8139879), (215917490555933625986250375471027745483/9248196758478732693546875000000000000), (2039347330138130899982290136239899691/60613694967095006325000000000000000)⟩⟩,
    slabs := [⟨⟨(-157361/100000), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(251/840), (3/10)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (4609761/5000000), (35317/25000), (283239/100000)⟩,
   ⟨(13569589/25000000), (140729739/100000000), (580363/25000000)⟩, (87585459/5000000), (70613/50000), (282621/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip251Hull0
#print axioms Sharp.UniformTail.Strip251Hull0.hull_noisy
