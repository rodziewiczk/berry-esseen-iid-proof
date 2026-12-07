module

public import UniformTail.Multi226.Strip226Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip226Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip226Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(113/420), (227/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (5949/50000) (18891/20000) (3991/10000) (65559/100000) (5949/50000) (179/2500) (15185502756183935377654855748804765345034240629852201171594437/11224801027502661594147285387557446782894476171995106250000000),
      ⟨(238646061/10000000), (1715079629951299989919103309/2797721171280000000000000000), (8696937500/42742804419), (66517339422237994631983913407747832787522821759971/3183645027902483831623733751948000000000000000000), (179184824456103782269223191658782173994837177682513/5160749964351280626070526898276000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(113/420), (227/840)⟩, ⟨(1850333350915849485027/4763300263040000000000), (9487800821/20000000000)⟩, (12560319/10000000), (148121/100000), (307119/100000)⟩,
   ⟨(2262301796/4528877805), (149473113/100000000), (3077541/100000000)⟩, (238646061/10000000), (148121/100000), (307119/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip226Hull3
#print axioms Sharp.UniformTail.Strip226Hull3.hull_noisy
