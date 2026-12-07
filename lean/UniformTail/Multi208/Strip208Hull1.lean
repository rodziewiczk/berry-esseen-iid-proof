module

public import UniformTail.Multi208.Strip208Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip208Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip208Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(26/105), (209/840)⟩ ⟨(-16871/20000), (-879/25000)⟩ (12143/100000) (47281/50000) (21229/50000) (68183/100000) (12143/100000) (1671/25000) (46639214464174534408011927212408460891242205069646644065951/32601466885063977273619183155632813598569077245225000000000),
      ⟨(56371309/2000000), (2245295398995014609719103309/2723636126610000000000000000), (1648487500/8528387427), (434686225134186363648255775408437514647587696603/21805926045176931206665383311100000000000000000), (6135128752134066158307531851148774976202061949531/169404990527232834788269466341500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(26/105), (209/840)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (2966911/2000000), (76403/50000), (16307/5000)⟩,
   ⟨(3564227575/7065096464), (158472259/100000000), (661253/20000000)⟩, (56371309/2000000), (152893/100000), (40743/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip208Hull1
#print axioms Sharp.UniformTail.Strip208Hull1.hull_noisy
