module

public import UniformTail.Multi260.Strip260Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip260Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip260Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(13/42), (87/280)⟩ ⟨(1949/100000), (4613/4000)⟩ (10171/100000) (94799/100000) (8811/25000) (2387/4000) (10171/100000) (7369/100000) (98820295243/80000000000),
      ⟨(169668347/10000000), (100901429341216683613233701/323950227720000000000000000), (87453125/398376762), (7010057626985701161309486183332413014243/293935745426994125182000000000000000000), (60015984723675765541703294315882483743/1823361589413955676400000000000000000)⟩⟩,
    slabs := [⟨⟨(1949/100000), (4613/4000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(13/42), (87/280)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (8929913/10000000), (141223/100000), (275213/100000)⟩,
   ⟨(27510443/50000000), (27200871/20000000), (304793/12500000)⟩, (169668347/10000000), (141283/100000), (3431/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip260Hull2
#print axioms Sharp.UniformTail.Strip260Hull2.hull_noisy
