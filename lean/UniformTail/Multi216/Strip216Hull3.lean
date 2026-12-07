module

public import UniformTail.Multi216.Strip216Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip216Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip216Hull3.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/35), (31/120)⟩ ⟨(-16871/20000), (-879/25000)⟩ (3321/25000) (93987/100000) (21479/50000) (34363/50000) (3321/25000) (303/4000) (22304504500512196181789558774191886238011101902731239830601/16017658988702160595750432016493120345694751058780000000000),
      ⟨(33883897/1250000), (25984944055671389622326017/35813307240000000000000000), (172437500/868314321), (24269180285912364539015806085595636887416289483/1218655542803998278164745846000000000000000000), (896395066502058316284472752419738675707896808493/25666668862422162157702844274000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/35), (31/120)⟩, ⟨(72694968610474829089/195220000000000000000), (9421889037/20000000000)⟩, (1783363/1250000), (154063/100000), (321031/100000)⟩,
   ⟨(2176487537/4486132475), (152916769/100000000), (3520631/100000000)⟩, (33883897/1250000), (154099/100000), (320649/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip216Hull3
#print axioms Sharp.UniformTail.Strip216Hull3.hull_noisy
