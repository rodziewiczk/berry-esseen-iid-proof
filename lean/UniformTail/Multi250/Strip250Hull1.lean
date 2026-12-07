module

public import UniformTail.Multi250.Strip250Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip250Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip250Hull1.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(25/84), (251/840)⟩ ⟨(-40369/50000), (-47/25000)⟩ (13387/100000) (46687/50000) (38657/100000) (6357/10000) (13387/100000) (1159/12500) (134319494848502018750080993224826407183746386326153939735217/106049298952324405680035012638002485136303537607260000000000),
      ⟨(213088211/10000000), (101731479009667923956282119/262157982660000000000000000), (9239937500/42665319837), (1767488315872073428000583543966708085605058960121/78396172100977849100036283243000000000000000000), (30262375505785447474602376034779017025466923304203/929685202224465821574592631803800000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(25/84), (251/840)⟩, ⟨(83402281756707328692867/228886400000000000000000), (9666763839/20000000000)⟩, (11215169/10000000), (73513/50000), (28839/10000)⟩,
   ⟨(5012114637/9233321558), (136420329/100000000), (3253243/100000000)⟩, (213088211/10000000), (7351/5000), (143637/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip250Hull1
#print axioms Sharp.UniformTail.Strip250Hull1.hull_noisy
