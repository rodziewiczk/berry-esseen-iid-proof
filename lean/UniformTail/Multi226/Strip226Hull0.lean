module

public import UniformTail.Multi226.Strip226Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip226Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip226Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(113/420), (227/840)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (9637/100000) (19101/20000) (38477/100000) (65861/100000) (9637/100000) (5829/100000) (10537224016261961189468741118038090756059480234180397/7776948298206034373664268137831317863949325000000000),
      ⟨(217460833/10000000), (1715079629951299989919103309/2797721171280000000000000000), (434846875/2149714917), (864105517642959280603735933015468167902503/40762435635757602809532000000000000000000), (7808403968189591655299258362187013588293/222788522602798090797600000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(113/420), (227/840)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (11445307/10000000), (14533/10000), (154797/50000)⟩,
   ⟨(49896071/100000000), (6089961/4000000), (125363/5000000)⟩, (217460833/10000000), (145371/100000), (308693/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip226Hull0
#print axioms Sharp.UniformTail.Strip226Hull0.hull_noisy
