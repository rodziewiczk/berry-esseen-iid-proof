module

public import UniformTail.Multi247.Strip247Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip247Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip247Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(247/840), (31/105)⟩ ⟨(-160327/100000), (-80737/100000)⟩ (4977/50000) (95087/100000) (36413/100000) (15537/25000) (4977/50000) (27/400) (8771093911675789647065117349410690155649803097713/6867694793555337272678205634305166386640000000000),
      ⟨(184990479/10000000), (107874352440406024256282119/261249382170000000000000000), (1835200000/8603386533), (232153757153902100401624795960514621712287/10168310471913134159309250000000000000000), (732312121686433130349439576662139924637/21750027016604039065500000000000000000)⟩⟩,
    slabs := [⟨⟨(-160327/100000), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(247/840), (31/105)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (9736341/10000000), (17813/12500), (71987/25000)⟩,
   ⟨(5309321/10000000), (70972553/50000000), (491187/20000000)⟩, (184990479/10000000), (28501/20000), (287153/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip247Hull0
#print axioms Sharp.UniformTail.Strip247Hull0.hull_noisy
