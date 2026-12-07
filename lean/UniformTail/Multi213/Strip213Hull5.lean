module

public import UniformTail.Multi213.Strip213Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull5.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-16871/20000), (-879/25000)⟩ (12563/100000) (94357/100000) (10677/25000) (13659/20000) (12563/100000) (1753/25000) (1138670123906033071742826061818777318675940479216581464649538791/809645006688581065966089717855655468871288180504381900000000000),
      ⟨(33883897/1250000), (2090860597214816104219103309/2745081966060000000000000000), (8372750000/42615855513), (8096450066885810659660897178556554688712881805043819/409732644381097482300275929391883000000000000000000), (1985521085047628522715308409938798960979590369737757/56077265664724999392623734931031000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(72694968610474829089/195220000000000000000), (9421889037/20000000000)⟩, (1783363/1250000), (30719/20000), (322593/100000)⟩,
   ⟨(68208393639/142389264992), (155381851/100000000), (3365407/100000000)⟩, (33883897/1250000), (153559/100000), (10069/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull5
#print axioms Sharp.UniformTail.Strip213Hull5.hull_noisy
