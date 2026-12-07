module

public import UniformTail.Multi208.Strip208Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip208Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip208Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(26/105), (209/840)⟩ ⟨(-16871/20000), (-879/25000)⟩ (2811/25000) (95001/100000) (1049/2500) (16827/25000) (2811/25000) (1519/25000) (427275912902396326600002985837504718371531737287663188722574013/298582255241237301096978644781481356627367813410995800000000000),
      ⟨(33883897/1250000), (2245295398995014609719103309/2723636126610000000000000000), (8242437500/42746525577), (1492911276206186505484893223907406783136839067054979/76071294939606198912046482909879750000000000000000), (471263757889015711185248240766259604994664197788371/12974859116413966091223761394340650000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(26/105), (209/840)⟩, ⟨(72694968610474829089/195220000000000000000), (9335844077/20000000000)⟩, (1783363/1250000), (30389/20000), (64987/20000)⟩,
   ⟨(4225207419/8888272286), (159668881/100000000), (3069103/100000000)⟩, (33883897/1250000), (30389/20000), (6487/2000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip208Hull2
#print axioms Sharp.UniformTail.Strip208Hull2.hull_noisy
