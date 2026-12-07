module

public import UniformTail.Multi244.Strip244Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip244Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip244Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(61/210), (7/24)⟩ ⟨(-40833/50000), (-403/50000)⟩ (5601/50000) (18901/20000) (37133/100000) (7847/12500) (5601/50000) (7497/100000) (8019229783525757035166749154381033715544225062769003352207/6230730876265927506837263403542265109447693343030000000000),
      ⟨(202038153/10000000), (179452888098226481445586187/409076704350000000000000000), (46484375/218757528), (623073087626592750683726340354226510944769334303/27672903976661868684370402075500000000000000000), (1783641864113734413002763302779357588445554889/53018795634697293576471514575000000000000000)⟩⟩,
    slabs := [⟨⟨(-40833/50000), (-403/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(61/210), (7/24)⟩, ⟨(207323360697569219403/518440000000000000000), (9642064131/20000000000)⟩, (10633587/10000000), (71759/50000), (290327/100000)⟩,
   ⟨(540097832/1016085215), (141727159/100000000), (86701/3125000)⟩, (202038153/10000000), (143567/100000), (289843/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip244Hull1
#print axioms Sharp.UniformTail.Strip244Hull1.hull_noisy
