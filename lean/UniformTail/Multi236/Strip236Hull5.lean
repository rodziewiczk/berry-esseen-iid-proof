module

public import UniformTail.Multi236.Strip236Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip236Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip236Hull5.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(59/210), (79/280)⟩ ⟨(-13/1000), (125963/100000)⟩ (11211/100000) (1893/2000) (38343/100000) (64607/100000) (11211/100000) (1781/25000) (8832950083954503144514823241137539901556116304987/6718084029763499238801205662595772961068750000000),
      ⟨(53262187/2500000), (161258522457322553213233701/315029760500000000000000000), (198487500/952258307), (1074893444762159878208192906015323673771/49928828560874335891000000000000000000), (1606398365242472998478728760591470037049/47411446735781837527000000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (125963/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(59/210), (79/280)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (2803273/2500000), (29117/20000), (300113/100000)⟩,
   ⟨(49883961/100000000), (145501629/100000000), (566157/20000000)⟩, (53262187/2500000), (72761/50000), (59749/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip236Hull5
#print axioms Sharp.UniformTail.Strip236Hull5.hull_noisy
