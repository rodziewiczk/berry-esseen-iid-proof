module

public import UniformTail.Multi249.Strip249Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip249Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip249Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(83/280), (25/84)⟩ ⟨(-158867/100000), (-80737/100000)⟩ (4861/50000) (95169/100000) (7197/20000) (30817/50000) (4861/50000) (267/4000) (470360651329957671436920543967710306868770823549517/370186934157103405386806809608459302910624000000000),
      ⟨(180102083/10000000), (103759096091580624056282119/261857241450000000000000000), (2304687500/10761587613), (7712842520279645750100088082685824959387/334039829635749467325375000000000000000), (196854828386627711190577491146812471637/5853573386723840116500000000000000000)⟩⟩,
    slabs := [⟨⟨(-158867/100000), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(83/280), (25/84)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (9479057/10000000), (70917/50000), (285901/100000)⟩,
   ⟨(53679161/100000000), (141326731/100000000), (597307/25000000)⟩, (180102083/10000000), (141813/100000), (284959/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip249Hull0
#print axioms Sharp.UniformTail.Strip249Hull0.hull_noisy
