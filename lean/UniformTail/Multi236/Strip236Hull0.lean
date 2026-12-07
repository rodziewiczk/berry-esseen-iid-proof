module

public import UniformTail.Multi236.Strip236Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip236Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip236Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(59/210), (79/280)⟩ ⟨(-16351/10000), (-20601/25000)⟩ (5069/50000) (23787/25000) (37673/100000) (32173/50000) (5069/50000) (3237/50000) (20178315612749473615624565806879703136863222783439/15335309490260954910816211850412636115006250000000),
      ⟨(203877809/10000000), (161258522457322553213233701/315029760500000000000000000), (165406250/795704679), (1073471801491906151857266788734789975157/49101326961407734013000000000000000000), (11079248304082657801549674338080335797/323582700676444573000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16351/10000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(59/210), (79/280)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (10730411/10000000), (144277/100000), (299429/100000)⟩,
   ⟨(51045311/100000000), (146792789/100000000), (1283387/50000000)⟩, (203877809/10000000), (144249/100000), (149289/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip236Hull0
#print axioms Sharp.UniformTail.Strip236Hull0.hull_noisy
