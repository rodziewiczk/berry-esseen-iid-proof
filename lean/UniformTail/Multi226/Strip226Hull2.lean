module

public import UniformTail.Multi226.Strip226Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip226Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip226Hull2.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(113/420), (227/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6693/50000) (93761/100000) (20787/50000) (33787/50000) (6693/50000) (8189/100000) (132971/96000),
      ⟨(253479361/10000000), (1715079629951299989919103309/2797721171280000000000000000), (8696937500/42578969391), (43346475524031873305677264458749547618119348052383/2073351509741516299654060001916000000000000000000), (802906789608032223412695970885120134239047538050937/23493486396556286774128510867332000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(113/420), (227/840)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (13341019/10000000), (4733/3125), (78067/25000)⟩,
   ⟨(18321289499/35325482320), (73823873/50000000), (3449049/100000000)⟩, (253479361/10000000), (75759/50000), (77747/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip226Hull2
#print axioms Sharp.UniformTail.Strip226Hull2.hull_noisy
