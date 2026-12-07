module

public import UniformTail.Multi228.Strip228Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip228Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip228Hull5.txt"
private theorem count : cells.length = 17 := by decide +kernel
private def lookup (i : Fin 17) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 17) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 17 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/70), (229/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6939/50000) (93453/100000) (37597/100000) (33793/50000) (6939/50000) (171/2000) (12961/9600),
      ⟨(25375431/1000000), (150960763056747326156282119/255039192450000000000000000), (8744937500/42533340003), (94136342335824010803081267809684167670501496883100970653/4497099034641687080285625301903837558500000000000000000), (39280451451311589259709175316937284311877054660195976457727/1156063564745706173976487184848390938394500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/70), (229/840)⟩, ⟨(279587535546975152596029/676561358652160000000000), (179445299/400000000)⟩, (1335549/1000000), (142651/100000), (155369/50000)⟩,
   ⟨(4204100011/8805754933), (106634615323/71778119600), (3552517/100000000)⟩, (25375431/1000000), (17847/12500), (309469/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip228Hull5
#print axioms Sharp.UniformTail.Strip228Hull5.hull_noisy
