module

public import UniformTail.Multi228.Strip228Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip228Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip228Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/70), (229/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (1031/10000) (95107/100000) (18681/50000) (15821/25000) (1031/10000) (6337/100000) (310762731154638708365581970266037524353348151256197081927459/230734971160507758789169669797443212328724144564600000000000),
      ⟨(22231121/1000000), (150960763056747326156282119/255039192450000000000000000), (2186234375/10731345597), (4749695868136621892142996261422552448667/218819187087839884969500000000000000000), (530200106669837056088534698426898513122003/15012428082556485155709750000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/70), (229/840)⟩, ⟨(319874659267491641101887/810782032701440000000000), (9595314011/20000000000)⟩, (1170059/1000000), (28561/20000), (3767/1250)⟩,
   ⟨(2318228747/4453065265), (150300551/100000000), (665883/25000000)⟩, (22231121/1000000), (4466/3125), (3767/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip228Hull1
#print axioms Sharp.UniformTail.Strip228Hull1.hull_noisy
