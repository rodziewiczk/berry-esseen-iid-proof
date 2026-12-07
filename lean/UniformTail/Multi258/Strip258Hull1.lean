module

public import UniformTail.Multi258.Strip258Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip258Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip258Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/140), (37/120)⟩ ⟨(-9793/12500), (44/3125)⟩ (12931/100000) (93467/100000) (37609/100000) (30941/50000) (12931/100000) (9303/100000) (11424592317593540701748298570049039155706843478819364666530027/9200253918394608837665091859518871249987357334263680000000000),
      ⟨(1547037/78125), (135505556331147079245586187/415624530150000000000000000), (38387500/174433671), (28750794110036724487135904960266985181284993883461/1241425033068488978357962451318625000000000000000), (50649359114757612239272838620575060840417158514247/1573418966180333476104742984828500000000000000000)⟩⟩,
    slabs := [⟨⟨(-9793/12500), (44/3125)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/140), (37/120)⟩, ⟨(108422066389888108729/300964273344000000000), (9705132011/20000000000)⟩, (81423/78125), (72791/50000), (140207/50000)⟩,
   ⟨(5084421193/9233321558), (66750719/50000000), (618481/20000000)⟩, (1547037/78125), (145641/100000), (34919/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip258Hull1
#print axioms Sharp.UniformTail.Strip258Hull1.hull_noisy
