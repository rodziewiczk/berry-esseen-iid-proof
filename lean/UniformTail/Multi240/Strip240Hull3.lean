module

public import UniformTail.Multi240.Strip240Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip240Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip240Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(2/7), (241/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (12377/100000) (94021/100000) (1208/3125) (31899/50000) (12377/100000) (4023/50000) (16156808208305508907045103855165453240778948950447890125337/12427643643389565753755752429539340065325997138990625000000),
      ⟨(2726063/125000), (1351987808641744174519103309/2849595366240000000000000000), (2255609375/10684802457), (441871773987184560133537864161398757878257676053/20248688791368279159717254616000000000000000000), (1085475942786648475760925536025112384716479262142427/32335415684230076265143839622184000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(2/7), (241/840)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9521936877/20000000000)⟩, (143477/125000), (73091/50000), (14711/5000)⟩,
   ⟨(314088499/609651129), (28434839/20000000), (771423/25000000)⟩, (2726063/125000), (73159/50000), (58811/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip240Hull3
#print axioms Sharp.UniformTail.Strip240Hull3.hull_noisy
