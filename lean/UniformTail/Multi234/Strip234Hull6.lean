module

public import UniformTail.Multi234.Strip234Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip234Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip234Hull6.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(39/140), (47/168)⟩ ⟨(-13/1000), (63437/50000)⟩ (141/1250) (11831/12500) (7739/20000) (32511/50000) (141/1250) (1417/20000) (2735609422803696871170283579390438624142094049371487/2069118947558723835621491583787550364577032000000000),
      ⟨(10849551/500000), (1502316636922982381119103309/2827957522950000000000000000), (8885937500/42837906951), (86213289481613493150895482657814598524043/4039366273551110373049500000000000000000), (27127700800554362027719042285232486818891/798315551027722727426437500000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (63437/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(39/140), (47/168)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (571029/500000), (73049/50000), (302289/100000)⟩,
   ⟨(1979201/4000000), (146374469/100000000), (2861889/100000000)⟩, (10849551/500000), (146123/100000), (37613/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip234Hull6
#print axioms Sharp.UniformTail.Strip234Hull6.hull_noisy
