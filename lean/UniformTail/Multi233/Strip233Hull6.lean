module

public import UniformTail.Multi233.Strip233Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip233Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip233Hull6.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(233/840), (39/140)⟩ ⟨(-2/125), (637/500)⟩ (71/625) (47313/50000) (7771/20000) (13063/20000) (71/625) (443/6250) (653736339428750748742942538954532278542671090937/493101715089271844241827094533634314625000000000),
      ⟨(8775473/400000), (169793525149335786913233701/313807265730000000000000000), (984750000/4758444929), (1314937906904724917978205585423024839/61909188101787025624800000000000000), (928685081917802781863565040124201218759/27280622385259636529500000000000000000)⟩⟩,
    slabs := [⟨⟨(-2/125), (637/500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(233/840), (39/140)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (461867/400000), (146371/100000), (30303/10000)⟩,
   ⟨(24613757/50000000), (146758233/100000000), (2888879/100000000)⟩, (8775473/400000), (29277/20000), (302161/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip233Hull6
#print axioms Sharp.UniformTail.Strip233Hull6.hull_noisy
