module

public import UniformTail.Multi226.Strip226Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip226Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip226Hull5.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(113/420), (227/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (1347/10000) (46829/50000) (37647/100000) (33583/50000) (1347/10000) (8191/100000) (16591702545614169176635536135694696303996913058400115474345760965938747/12286253664557338641348951811203721632298844893408662241161262500000000),
      ⟨(126539221/5000000), (1715079629951299989919103309/2797721171280000000000000000), (1739387500/8513953497), (327633431054862363769305381632099243527969197157564326430967/15812466732406496224112580509856870290076000000000000000000), (1076381264509993359967651215113218603771736602823269404566927/31588255284375608709177202347147247587132000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(113/420), (227/840)⟩, ⟨(791596175977611589143/1926800000000000000000), (179445299/400000000)⟩, (6659959/5000000), (28543/20000), (155571/50000)⟩,
   ⟨(4193571851/8888272286), (106634615323/71778119600), (693983/20000000)⟩, (126539221/5000000), (28563/20000), (77513/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip226Hull5
#print axioms Sharp.UniformTail.Strip226Hull5.hull_noisy
