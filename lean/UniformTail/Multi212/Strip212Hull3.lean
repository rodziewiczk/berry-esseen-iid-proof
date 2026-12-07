module

public import UniformTail.Multi212.Strip212Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-16871/20000), (-879/25000)⟩ (12299/100000) (11811/12500) (21333/50000) (17043/25000) (12299/100000) (273/4000) (380346159842789212730016942726871498753830057338642531593755183/269515638407638245367410356656413389510292453910601600000000000),
      ⟨(33883897/1250000), (235700821653428422813233701/304538585470000000000000000), (463718750/2368983841), (252670911007160855031947209365387552665899175541189/12800509195368870983202337108233312500000000000000), (73516361661045540792513353184573069941278330099929/2066728515142678367669122733253500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(72694968610474829089/195220000000000000000), (9421889037/20000000000)⟩, (1783363/1250000), (767/500), (161687/50000)⟩,
   ⟨(68208393639/142389264992), (156233887/100000000), (1653391/50000000)⟩, (33883897/1250000), (76739/50000), (322793/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull3
#print axioms Sharp.UniformTail.Strip212Hull3.hull_noisy
