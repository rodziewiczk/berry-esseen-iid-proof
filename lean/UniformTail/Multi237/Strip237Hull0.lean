module

public import UniformTail.Multi237.Strip237Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip237Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip237Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(79/280), (17/60)⟩ ⟨(-16351/10000), (-20601/25000)⟩ (2037/20000) (95113/100000) (37679/100000) (3211/5000) (2037/20000) (6541/100000) (40633894052308365733124415677683407679875197090447/30968804423321477148369519416311096377725000000000),
      ⟨(202601123/10000000), (18521582554933289322326017/36868652280000000000000000), (45687500/219213171), (530893846221089347409578575142002571289/24211475186634665838000000000000000000), (2526892672086670380833671700387126436127/74004107020748849538000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16351/10000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(79/280), (17/60)⟩, ⟨(69820598821888108729/195220000000000000000), (4814639277/10000000000)⟩, (10663217/10000000), (144213/100000), (29867/10000)⟩,
   ⟨(5116371/10000000), (73132693/50000000), (642981/25000000)⟩, (202601123/10000000), (28867/20000), (297653/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip237Hull0
#print axioms Sharp.UniformTail.Strip237Hull0.hull_noisy
