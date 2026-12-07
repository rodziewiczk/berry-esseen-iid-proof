module

public import UniformTail.Multi206.Strip206Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip206Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip206Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(103/420), (69/280)⟩ ⟨(-16871/20000), (-879/25000)⟩ (1153/10000) (94847/100000) (41743/100000) (67379/100000) (1153/10000) (6267/100000) (23064853159951618399342912439300506542286397280647493156463903/16007014337318878846572682275404313611648723629721600000000000),
      ⟨(281437937/10000000), (256512209902454890213233701/301651703150000000000000000), (303312500/1581651253), (312636998775759352472122700691490500227514133393/15680121954055373089948346516130859375000000000), (29443902413730599968792107742382937243243560811/802674683903143091545028332375000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(103/420), (69/280)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (14812523/10000000), (151159/100000), (16307/5000)⟩,
   ⟨(3564227575/7065096464), (32059331/20000000), (3164209/100000000)⟩, (281437937/10000000), (75661/50000), (40743/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip206Hull1
#print axioms Sharp.UniformTail.Strip206Hull1.hull_noisy
