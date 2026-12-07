module

public import UniformTail.Multi222.Strip222Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip222Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip222Hull0.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/140), (223/840)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (9689/100000) (47767/50000) (19567/50000) (33321/50000) (9689/100000) (5717/100000) (1733425608756592432632870751568364836028343677481289/1264101496423351053346824433780310258899200000000000),
      ⟨(45131783/2000000), (166067552613223526756282119/252908596710000000000000000), (8599437500/42976226601), (39503310610815066109229325489469569795199/1895570467674366624660750000000000000000), (27577858973260997738620832824293824048671/780867690366233340081750000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/140), (223/840)⟩, ⟨(711859244714668009/1952200000000000000), (2389220807/5000000000)⟩, (2375357/2000000), (18311/12500), (39217/12500)⟩,
   ⟨(24584523/50000000), (154206859/100000000), (2548239/100000000)⟩, (45131783/2000000), (29313/20000), (9787/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip222Hull0
#print axioms Sharp.UniformTail.Strip222Hull0.hull_noisy
