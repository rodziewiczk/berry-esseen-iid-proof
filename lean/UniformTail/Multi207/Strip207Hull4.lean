module

public import UniformTail.Multi207.Strip207Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip207Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip207Hull4.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(69/280), (26/105)⟩ ⟨(-16871/20000), (-879/25000)⟩ (1649/12500) (94131/100000) (20407/50000) (68757/100000) (1649/12500) (7067/100000) (13968985194466470503540957784040147192381525462532180984045003/9760188968066348182883431449243623330090134123516387500000000),
      ⟨(144485671/5000000), (2276842603386054310819103309/2719264607010000000000000000), (102700000/531445131), (260271705815102618210224838646496622135736909960437/13678789090442277775481316548441625000000000000000), (50981087925199460785535021307216052580317791240949/1435278043159360050483425828200875000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-256581/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩,
      ⟨⟨(-256581/400000), (-87871/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-87871/200000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(69/280), (26/105)⟩, ⟨(19521102991018732441/48805000000000000000), (441568529/1000000000)⟩, (7604509/5000000), (148807/100000), (164477/50000)⟩,
   ⟨(3769184337/8645055482), (157780659/100000000), (44909/1250000)⟩, (144485671/5000000), (148901/100000), (8189/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip207Hull4
#print axioms Sharp.UniformTail.Strip207Hull4.hull_noisy
