module

public import UniformTail.Multi246.Strip246Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip246Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip246Hull1.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/140), (247/840)⟩ ⟨(-40369/50000), (-47/25000)⟩ (13397/100000) (23359/25000) (19521/50000) (8019/12500) (13397/100000) (9077/100000) (27008715930687457722818703704510027310044224530888533279633/21108273194689743208289743216310126621037529775861250000000),
      ⟨(218809681/10000000), (1209581908780505967919103309/2870364741930000000000000000), (9154437500/42651270459), (625430316879696095060436836038818566549260141507/28136500218264071496735868033500000000000000000), (1690150014679364400289657596856874936387042283013/51515539569188982443814236080950000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/140), (247/840)⟩, ⟨(83402281756707328692867/228886400000000000000000), (9642064131/20000000000)⟩, (11516299/10000000), (73741/50000), (145913/50000)⟩,
   ⟨(4895650928/9144766935), (27639109/20000000), (3285101/100000000)⟩, (218809681/10000000), (147483/100000), (290849/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip246Hull1
#print axioms Sharp.UniformTail.Strip246Hull1.hull_noisy
