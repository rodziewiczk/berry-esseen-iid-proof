module

public import UniformTail.Multi271.Strip271Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip271Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip271Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(271/840), (34/105)⟩ ⟨(-5943/4000), (-75377/100000)⟩ (9097/100000) (95207/100000) (1361/4000) (57167/100000) (9097/100000) (218/3125) (630641966177/525000000000),
      ⟨(18412691/1250000), (701505513879513440419103309/2947948439310000000000000000), (965600000/4315638789), (157593787772811519283666388443681144013093/6275831814633901439965500000000000000000), (277304336381967113295390525577115532229/8468975711051550360618750000000000000)⟩⟩,
    slabs := [⟨⟨(-5943/4000), (-75377/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(271/840), (34/105)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (969089/1250000), (70053/50000), (132313/50000)⟩,
   ⟨(11625721/20000000), (132811211/100000000), (213971/10000000)⟩, (18412691/1250000), (17517/12500), (8244/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip271Hull0
#print axioms Sharp.UniformTail.Strip271Hull0.hull_noisy
