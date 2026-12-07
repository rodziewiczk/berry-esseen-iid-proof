module

public import UniformTail.Multi250.Strip250Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip250Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip250Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(25/84), (251/840)⟩ ⟨(-189/100000), (119489/100000)⟩ (2113/20000) (47373/50000) (18167/50000) (1928/3125) (2113/20000) (7263/100000) (334322382837012427058846141181599653198742617669189/263896039840511902811081703261606992578920000000000),
      ⟨(186191887/10000000), (101731479009667923956282119/262157982660000000000000000), (2309984375/10739986992), (2199133665337599190092347527180058271491/96047704317957415359000000000000000000), (9061866313354772371147425988977134509651/272080525802388728649000000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (119489/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(25/84), (251/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (9799573/10000000), (14249/10000), (285163/100000)⟩,
   ⟨(52906437/100000000), (17481559/12500000), (40393/1562500)⟩, (186191887/10000000), (71259/50000), (11369/4000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip250Hull3
#print axioms Sharp.UniformTail.Strip250Hull3.hull_noisy
