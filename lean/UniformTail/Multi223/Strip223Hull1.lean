module

public import UniformTail.Multi223.Strip223Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip223Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip223Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(223/840), (4/15)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (10329/100000) (11889/12500) (1132/3125) (62771/100000) (10329/100000) (6191/100000) (9236933036162064897663931586512082791922651802943986125267/6757661416180104559519313828075451397600853118093250000000),
      ⟨(5825229/250000), (256928156361345584745586187/397994974920000000000000000), (176000000/875658627), (709054029630413019098946128624730854086261/33017904615795502141974000000000000000000), (22209909754672506211665653833846563743/619924337169077936400000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(223/840), (4/15)⟩, ⟨(279891758397321890321/727104000000000000000), (2389220807/5000000000)⟩, (306591/250000), (5599/4000), (303759/100000)⟩,
   ⟨(562627558/1105541597), (6106201/4000000), (2704597/100000000)⟩, (5825229/250000), (140013/100000), (60717/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip223Hull1
#print axioms Sharp.UniformTail.Strip223Hull1.hull_noisy
